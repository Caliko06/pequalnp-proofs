import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88159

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

def m_0 : Nat := 0x4444000044440000
def s_0 : List Nat := [0x404000004040000, 0x44000000440000, 0x44440000]
def g_0 : Nat := 0x4000004440000
def ep_0 : Nat := 0x440000000000000000000000004000000400000000400000400000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x4444000044440000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x4444000044440000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xc0c00000c0c0000
def s_1 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_1 : Nat := 0x40000040c0000
def ep_1 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_1 : ep_1 = edgePack 0xc0c00000c0c0000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xcc000000cc0000
def s_2 : List Nat := [0x44000000440000, 0xc0000000c0000, 0xcc0000]
def g_2 : Nat := 0x40000004c0000
def ep_2 : Nat := 0x48000000000000000000000000000000000000000400000008000000000000000000000004000000400000
theorem epk_2 : ep_2 = edgePack 0xcc000000cc0000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xcc000000cc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xf000f0000000000
def s_4 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_4 : Nat := 0x100070000000000
def ep_4 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_4 : ep_4 = edgePack 0xf000f0000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcccc
def s_5 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_5 : Nat := 0x44c
def ep_5 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_5 : ep_5 = edgePack 0xcccc g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcccc0000
def s_6 : List Nat := [0x44440000, 0xc0c0000, 0xcc0000]
def g_6 : Nat := 0x44c0000
def ep_6 : Nat := 0x480000000000000408000000000000000000000000000004400000
theorem epk_6 : ep_6 = edgePack 0xcccc0000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf0f000000000000
def s_7 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_7 : Nat := 0x107000000000000
def ep_7 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_7 : ep_7 = edgePack 0xf0f000000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xff00
def s_8 : List Nat := [0x5500, 0x3300, 0xf00]
def g_8 : Nat := 0x1700
def ep_8 : Nat := 0x60000000000000012000000000000001400
theorem epk_8 : ep_8 = edgePack 0xff00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xff0000000000
def s_9 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_9 : Nat := 0x170000000000
def ep_9 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_9 : ep_9 = edgePack 0xff0000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xff000000000000
def s_10 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_10 : Nat := 0x17000000000000
def ep_10 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_10 : ep_10 = edgePack 0xff000000000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_10 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 1 bds_10 (dagTraceF m_10 s_10 3 f_10) (cur_10 0) s_10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10 : treeBlockF 0 1 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) i = true := fun _ h1 h2 => treeBlockF_at nb_10 h1 h2
theorem lb_10 : LowerBin m_10 s_10 g_10 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x4444444444444444
def s_11 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_11 : Nat := 0x4044404440444
def ep_11 : Nat := 0x440000000000440000000000004004000400040000404000400040000000000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x4444444444444444 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_3
theorem sub_11 : ∀ b ∈ bds_11, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xc0c0c0c0c0c0c0c
def s_12 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_12 : Nat := 0x40404040c040c
def ep_12 : Nat := 0x408000800000400000000000004000000080008000000000000000000000000000000000004040404000400
theorem epk_12 : ep_12 = edgePack 0xc0c0c0c0c0c0c0c g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcc00cc00cc00cc
def s_13 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_13 : Nat := 0x40044004c004c
def ep_13 : Nat := 0x48000800000040000000000000000000000000000400000008000800000000000000000004004400400040
theorem epk_13 : ep_13 = edgePack 0xcc00cc00cc00cc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_13 : ∀ b ∈ bds_13, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_14 : Nat := 0x100070005000700
def ep_14 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x5555000055550000
def s_15 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_15 : Nat := 0x1115000015550000
def ep_15 : Nat := 0x440000000000000000000000004000000400000000400000400000011100000100000000000000000000000
theorem epk_15 : ep_15 = edgePack 0x5555000055550000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_15 : ∀ b ∈ bds_15, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccc0000cccc
def s_16 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_16 : Nat := 0x4440000044c
def ep_16 : Nat := 0x800000000000000000000004000000048000004000000040800000000000000000000044400000440
theorem epk_16 : ep_16 = edgePack 0xcccc0000cccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_16 : ∀ b ∈ bds_16, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcccc0000cccc0000
def s_17 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_17 : Nat := 0x40000044c0000
def ep_17 : Nat := 0x448000000000000000000000004000000480000000400000408000000000000000000000004000004400000
theorem epk_17 : ep_17 = edgePack 0xcccc0000cccc0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_6
theorem sub_17 : ∀ b ∈ bds_17, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_17_1 (Nat.sub p 32)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_18 : Nat := 0xf0f00000f0f0000
def s_18 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_18 : Nat := 0x1070000050f0000
def ep_18 : Nat := 0x4080000000000000000000000060000000a0000000000000000000001020000000000000104000005000000
theorem epk_18 : ep_18 = edgePack 0xf0f00000f0f0000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff000000ff0000
def s_19 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_19 : Nat := 0x170000005f0000
def ep_19 : Nat := 0x4800000000000000000000000000000000000000060000000a000000120000000000000014000000500000
theorem epk_19 : ep_19 = edgePack 0xff000000ff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_10, s_10, 4, g_10)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_10
theorem sub_19 : ∀ b ∈ bds_19, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x5555555500000000
def s_20 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_20 : Nat := 0x1115155500000000
def ep_20 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_20 : ep_20 = edgePack 0x5555555500000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_20 : ∀ b ∈ bds_20, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_21 : Nat := 0x4044400000000
def ep_21 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_21 : ep_21 = edgePack 0xcccccccc00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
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
def g_22 : Nat := 0x107070700000000
def ep_22 : Nat := 0x600000000000006000000000000000000000000000001020202000000000104040400000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_7
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x15001700
def ep_23 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00000000
def s_24 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_24 : Nat := 0x17005700000000
def ep_24 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_24 : ep_24 = edgePack 0xff00ff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff0000000000
def s_25 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_25 : Nat := 0x1100170000000000
def ep_25 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_25 : ep_25 = edgePack 0xff00ff0000000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_9, s_9, 4, g_9)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_9
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff
def s_26 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_26 : Nat := 0x175f
def ep_26 : Nat := 0x48000000000000060a00000000000012000000000000001450
theorem epk_26 : ep_26 = edgePack 0xffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_8, s_8, 4, g_8)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_8
theorem sub_26 : ∀ b ∈ bds_26, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000
def s_27 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_27 : Nat := 0x155f0000
def ep_27 : Nat := 0x4a000000000000040a000000000000100000000000000015500000
theorem epk_27 : ep_27 = edgePack 0xffff0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff00000000
def s_28 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_28 : Nat := 0x175700000000
def ep_28 : Nat := 0x4000000000000006020000000000001202000000000000145400000000
theorem epk_28 : ep_28 = edgePack 0xffff00000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_28 : ∀ b ∈ bds_28, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff000000000000
def s_29 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_29 : Nat := 0x1117000000000000
def ep_29 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_29 : ep_29 = edgePack 0xffff000000000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_10, s_10, 4, g_10)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_10
theorem sub_29 : ∀ b ∈ bds_29, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0x5555555555555555
def s_30 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_30 : Nat := 0x1115155515551555
def ep_30 : Nat := 0x440000000000440000000000004004000400040000404000400040011101000100010000000000000000000
theorem epk_30 : ep_30 = edgePack 0x5555555555555555 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_15
  · exact lb_20
theorem sub_30 : ∀ b ∈ bds_30, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xcccccccccccccccc
def s_31 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_31 : Nat := 0x40444044c044c
def ep_31 : Nat := 0x448000800000440000000000004004000480048000404000408040800000000000000000004044404400440
theorem epk_31 : ep_31 = edgePack 0xcccccccccccccccc g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_12
  · exact lb_13
theorem sub_31 : ∀ b ∈ bds_31, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 7 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f0f0f0f0f0f0f
def s_32 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_32 : Nat := 0x1070707050f070f
def ep_32 : Nat := 0x4080008000006000000020000060000000a0008000000000000000001020202000002000104040405000400
theorem epk_32 : ep_32 = edgePack 0xf0f0f0f0f0f0f0f g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18), (m_22, s_22, 5, g_22)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_14
  · exact lb_18
  · exact lb_22
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_32 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 1 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 1 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff00ff00ff
def s_33 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_33 : Nat := 0x170057005f005f
def ep_33 : Nat := 0x4800080000004000000000000000000000000000060002000a000a00120002000000000014005400500050
theorem epk_33 : ep_33 = edgePack 0xff00ff00ff00ff g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19), (m_24, s_24, 5, g_24)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_19
  · exact lb_24
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00ff00ff00ff00
def s_34 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_34 : Nat := 0x1100170015001700
def ep_34 : Nat := 0x400000000000600000002000000000000000000000006000400060011001200100012001100140015001400
theorem epk_34 : ep_34 = edgePack 0xff00ff00ff00ff00 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_23, s_23, 5, g_23), (m_8, s_8, 4, g_8), (m_25, s_25, 5, g_25)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_23
  · exact lb_8
  · exact lb_25
theorem sub_34 : ∀ b ∈ bds_34, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7100e1c325052a07140d1c113838710d3dda5a34716867108e1d001f 7 127 3 7 10 1023 15 32767
def f_34 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 9 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 9 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 9 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 9 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffff0000ffff
def s_35 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_35 : Nat := 0x17570000175f
def ep_35 : Nat := 0x800000000000000000000004000000048000006020000060a00001202000012000000145400001450
theorem epk_35 : ep_35 = edgePack 0xffff0000ffff g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_26, s_26, 5, g_26), (m_8, s_8, 4, g_8), (m_28, s_28, 5, g_28)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_26
  · exact lb_8
  · exact lb_28
theorem sub_35 : ∀ b ∈ bds_35, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7120e10335c52b87140d2211243851093dd25a24714867128e11001f 7 127 3 7 10 1023 15 32767
def f_35 : Nat → Nat × Nat := unpackForestF 0x64f325dd72ab86475222490c8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 9 bds_35 (dagTraceF m_35 s_35 6 f_35) (cur_35 0) s_35 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 9 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffff0000ffff0000
def s_36 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_36 : Nat := 0x11170000155f0000
def ep_36 : Nat := 0x4480000000000000000000000060000004a000000060000040a000011120000100000001114000015500000
theorem epk_36 : ep_36 = edgePack 0xffff0000ffff0000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17), (m_15, s_15, 5, g_15), (m_18, s_18, 5, g_18)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_15
  · exact lb_18
theorem sub_36 : ∀ b ∈ bds_36, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 7 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffffffff
def s_37 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_37 : Nat := 0x155f175f
def ep_37 : Nat := 0x20000000000004a004800000000040a060a00000000100012000000000015501450
theorem epk_37 : ep_37 = edgePack 0xffffffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23), (m_26, s_26, 5, g_26), (m_5, s_5, 4, g_5), (m_27, s_27, 5, g_27)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_26
  · exact lb_5
  · exact lb_27
theorem sub_37 : ∀ b ∈ bds_37, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7120e10335c52b87140d2211243851093dd25a24714867128e11001f 7 127 3 7 10 1023 15 32767
def f_37 : Nat → Nat × Nat := unpackForestF 0x64f325dd72ab86475222490c8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 9 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37 : treeBlockF 0 9 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 9 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 9 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := fun _ h1 h2 => treeBlockF_at nb_37 h1 h2
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffffffff00000000
def s_38 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_38 : Nat := 0x1117175700000000
def ep_38 : Nat := 0x640000000000006004000000000000606020000000011121202000000001114145400000000
theorem epk_38 : ep_38 = edgePack 0xffffffff00000000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_25, s_25, 5, g_25), (m_28, s_28, 5, g_28), (m_29, s_29, 5, g_29), (m_3, s_3, 4, g_3)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_20
  · exact lb_21
  · exact lb_22
  · exact lb_24
  · exact lb_25
  · exact lb_28
  · exact lb_29
  · exact lb_3
theorem sub_38 : ∀ b ∈ bds_38, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xfaa8b0cc01 0x7a4af48ce4b6494b925924360b7414d825d043f17bd2f7a52725b24a5c92c921b05ba0a6c12e821f69e890c91db94f928724edc9bb92f9247613f421e83bb06f60bf411c81f7036e05e409801f 10 1023 5 31 11 2047 15 32767
def f_38 : Nat → Nat × Nat := unpackForestF 0x190f1d81f 1 10
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 3 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38 : treeBlockF 0 3 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 3 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 3 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 3 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := fun _ h1 h2 => treeBlockF_at nb_38 h1 h2
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def g_39 : Nat := 0x11171757155f175f
def ep_39 : Nat := 0x4480008000006400000020000060040004a004800060602040a060a11121202100012001114145415501450
theorem epk_39 : ep_39 = edgePack fullMask g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 8, g_31), (m_38, s_38, 8, g_38), (m_36, s_36, 8, g_36), (m_32, s_32, 7, g_32), (m_34, s_34, 7, g_34), (m_37, s_37, 7, g_37), (m_33, s_33, 6, g_33), (m_35, s_35, 7, g_35), (m_30, s_30, 6, g_30), (m_17, s_17, 7, g_17), (m_11, s_11, 5, g_11), (m_14, s_14, 5, g_14), (m_23, s_23, 5, g_23), (m_13, s_13, 5, g_13), (m_12, s_12, 5, g_12), (m_24, s_24, 5, g_24), (m_3, s_3, 4, g_3), (m_21, s_21, 5, g_21), (m_26, s_26, 5, g_26), (m_20, s_20, 5, g_20), (m_15, s_15, 5, g_15), (m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8), (m_22, s_22, 5, g_22), (m_19, s_19, 5, g_19), (m_25, s_25, 5, g_25), (m_7, s_7, 4, g_7), (m_18, s_18, 5, g_18), (m_29, s_29, 5, g_29), (m_10, s_10, 4, g_10), (m_6, s_6, 4, g_6), (m_0, s_0, 4, g_0), (m_28, s_28, 5, g_28), (m_5, s_5, 4, g_5), (m_1, s_1, 4, g_1)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_31
  · exact lb_38
  · exact lb_36
  · exact lb_32
  · exact lb_34
  · exact lb_37
  · exact lb_33
  · exact lb_35
  · exact lb_30
  · exact lb_17
  · exact lb_11
  · exact lb_14
  · exact lb_23
  · exact lb_13
  · exact lb_12
  · exact lb_24
  · exact lb_3
  · exact lb_21
  · exact lb_26
  · exact lb_20
  · exact lb_15
  · exact lb_4
  · exact lb_8
  · exact lb_22
  · exact lb_19
  · exact lb_25
  · exact lb_7
  · exact lb_18
  · exact lb_29
  · exact lb_10
  · exact lb_6
  · exact lb_0
  · exact lb_28
  · exact lb_5
  · exact lb_1
theorem sub_39 : ∀ b ∈ bds_39, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc744bb31bac1b9c4b807ae67a2709e8f927187ab868486418640844884017f927f807e847e417a8f6e716174543547733cea30f02cd021ad166d093500630001 0x4b4c00b4780568c002c1a003d7d021af40435d801eba803c7e0078fa0691a80fa33010c5e0218ba016df8045bd005b7602b6e4056da802db3005b5e0076b400ed580ada9005b4e00b69a016d300ada5005b4902b690016d1802da2805b4402b684016d040ada0006a4d02b4940129240252401e24600d48a01a9100252080794d00f28a01e4f402c9a80586600b08c0161100241f00482e0078c8016db00adb4005b6401d6c0016d300ada4005b4402b68001292003522005844038cfc0435e8086bb003d650368fc0431e80863b01a4720078ca016df8055bd005b7602b6e4016d7801dad003b5602b6a4016d3802da6805b4c01d694016d24075a4005b4600b68a016d100ada1005b4102b68001a93402524806a4500948201e53403ca280793d00b26a0120f802417008d6f011ace0231bc04635808c670118c602b16c0562b806b6f00d6da01ad9c035b2804b630096b601ad5c035a7804b4b00d68e012d0c02d33805a6600b4ca02296c0452d008a570154ac02293c0ad27008a4b00749402291c01d23008a430114840128fc0251f00896f0112ce02655c094a781294700927e01a4dc0449780792d01124e01e49402c2b005d6e0218dc05717801dae815b590076aa056d440ada2806a5d0094b201a9540252880795d00f2aa0120b8086b7810d6702b8de0431ac08633815c6302b8b605715c035b7806b6d0096d601ad9c035b2804b5b00d6ae01ad3c025a5806b470096860169bc02d37005a6d02b4b60569680ad2b81725602b49e0569380ad25803a4a02b48e00e9180ad21815a4200947e0128f8094b78109670132ae04a53c094a380493f00d26e04a4bc03c9681292700f24a0161580241f015c6f0218d604319c0ae31806b6f0096d601ad9c025b1806b5500d69e012d2c035a3804b4301b4de0369b806d35808a6a01b4ce02299806d31815a6200b4aa03693c06d2700da4b00749403691c01d2300da4302b4840265bc04cb380994f01328e0124fc0349b80992f00f25a02649c03c9280585400907c0120b80713600aa680154c805698002d22003c7c0268e00489f00453c008a7402b4e0030950094be00796c02badc0575b40722e81045502b6d2056d8401dae805b590076aa016d440352e803a5900d4aa00e94403cae80795500b08c0120b80ae2a006a4400f2880161100ae3000e56e011ad402359806ab100c46602b8bc016d640ada4806a5d0074b201a95401d2880795d00f2aa0120b80a2b78115670078de0571ac01e33815c6302b8b600f15c035b7804b6b00d6ce012d8c025ad806b5700d69e01ad3401da5803b4700d68a0569bc07937015a6b0114d405699c04533015a6302b4c405696c0ad2d015a570164ac01693c02d27005a4d00747e00e8f8094b78129670132ae04a53c01ca380493f00d26e04a4bc03c9681292700f24a0161580241f02356f042ace0571bc10235815c6703a8c606516c0ae2b805b6f00b6dc016dac0c1b5005b6700b6cc016d8c0b1b1005b5b02a6b4016d5c02dab005b4f00b69c016d2c01da5005b4700768c016d0c051a1006a6f0094d601a99c02531804a5b00d4ae01a93c02525806a4700948604a5bc094b380995702529e04a51c02c9f80793d00b26e0164d40249780692700b0ac0120f802417010d7e007afa00f5d4086b9009d6a013acc00f1d801e3a809c6a0138cc06b1780862e80fb4d00969203ed14025a0805a7e0114f40169d808539009a6a00b4cc01697801d2d003a560354a401693802d26805a4c0214940169240d524005a4600b48a01691004521005a410114800128f80d51d005a3600946401e5d803caf00794e00f29801e4d802c3b00586600b0bc01613802c2600583e007afa0435e8086bb003d750078fc00f1f404e35009c660218bc04317407da6804b4901f68a012d0402d3f008a7a00b4ec06a9c804d35005a6600b4bc00e96801d2b01aa5200b49c01693402d2601aa4a00b49206a92002d23005a4500b48806a90802d2081aa4000947c06a8e802d1b004a3200f2ec01e57803ca300794400f26c0161d802c3300585e00b08c01611002c1f008d6f011ace0231bc04635808c670118c602716c04e2b808b6f0116d6022d9c045b1809b5b0136ae06ad3c065a581ab4701968601659c02cb30059650112b6022568044ab80995601129e06a538044a580394a01128e00e518044a180894201127e0124f80449d80693a01126e01a4d80449980493200b0ac0275bc04eb381ac6f0218d604319c0d631809c5b0138ae076dbc065b5810b670196c6026d6c04dab81ab4f01969606ad1c065a1807a6600f49c01e8d802cb780596e00b2da02656c04cad0099570132ac06a53c0d4a701a94b00729406a51c01ca301a9430352840324fc0249f01a93b00d27406a4dc0349b00c93300926401619802c2b00584e00b07c06b5b80d6b6809c5d0138aa06ada40d5b0803b5d00b6b200ed5402da8806a5d0094b201a9540252880584600b05c0275bc04eb3803c6f0358d600f19c0d631809c5b0078ae076dbc065b581db670196c6026d6c04dab815b4f007696032d2401da380cb4301968206a5bc020b701a96b0112d406a59c044b301a9630352c402656c04cad0099570132ac01653c02ca700594d01927e0124f80d49d80693a03526e01a4d80649980493200b0ac0160f804eb7809d6702b8de06b1ac0ae3381ac630138b602715c035b7804b6b00d6ce012d8c025ad806b5700d69e01ad38025a5806b47009686032d08034b780c96e00d2d601a5a8034b380896600d2c601a588034ad80695a00d2ae026558034a780c94e00d29600e528034a380394600d28601a50802c9b80593600b26a0161580241f009d6f013ace06b1bc0423581ac6700e8c602716c04e2b81db6f0196d6076d9c065b1809b5b0136ae076d3c065a581ab470196860169bc02d37005a6b00c4d401699c02d33005a6300a4c401696c04d2d005a5700b4ac01693c02d27005a4b00749401691c01d23005a430064840168fc0251f005a3b0044740168dc02d1b005a3300946401e59803ca700793600b0cc01615802c2700583ed0c8bf97515f299afe4535bc706af680d4e9f1a5d343479d04bf34c96e5712bc802538e2496f0c91dc111fb6723b67e46e9f48cd388afa5a15701328e9344fd2109ba3512f3c424e74017cd102b97f04a2c208e1fc1183501f84603704805e02409c0080b80003f 16 65535 6 63 11 2047 23 8388607
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x94c387f487818645848783c378ec78c0750f730872c172c06d956d806d416b875f715a934db44d414b093fae3e453e013c082fb221f718a516c70d2701ed0007 0x25a60584c0b0780f5f486bd0bd7607aea0f1f81e3eba46a828cc2f178862e84b4d0969412d2425a4403460968a3ed1025a0b527e094f4229d8253904a6a544cc2e9781d2d03a56094a4fc93825268fa4c094941292425243e2460948a3e910252104a41094801e5343ca28492d0f24a161f82c330585e0b09c16130241b048260b02c0f190753604a681f4c8129802c3204b480d6883e93025240fa4409480161305db21eb5c09698f19f886bd0bd7607acaed1f8863d10c76748e40f19425a684b490968a12d05793f04a7a154ec129c85d2f03a5a074ac12949c92704a4d1f49812928252484a481d48c12914752204a4209482129003ca6879450925a1e4942c3f0585e0b09c16130241b048260b02c135a47e3710c5e076dac0da41db2b7361094da129a4253284a610948a1e5b43cb28583e688d00f1901db604b68076c812d80251c0fa341f4682f1b9a2313145a178ac12db81db503b66096c4c0d6999ab0bb4e1f69a12934252284a3d09472128d425188793d0f26a161583c9a31468078c83adb181b40eb641f6c0160f026b784d6e09ada431bc86338fc5f1f8ba3f15db22a8bb6f216d62ed9da9b18bb5f076ba3ed6d91ac8bb57076aa3ed4c7da8af34b1768e129ac253484a67094c612984252b84a55094961291c251f84a3b0946e128cc94b7909671f2be1e5747cab879551328e4a4fc5c9b8492f0924e161182c1f08c6a118cc0edb825b504b66076c42ad6855ab08b4e1169a128f4251c84a35094621e4f43c9a8586e0b0ac1605826b784d6e09ada231bc563688c67118ca2317c462b88b6f076da22dac45b488b67076ca22d8d69b088b5f116b622d5c45a98ab4b1568e129bc253684a5f094b612964252984a51094961291c251f84a3b0946e128cc44b78796d112ce1e59444af889571328e4a4fc5c9b8492f0924e161b82c360585e0b08c1605826281eb6c1f6d03ed90f5b02b35409470368d02c2a0583c1fade3f5b87eb588d6a1face235987eb19ed62098bc2edbc85b58bb67546c62ed7c1dae8fb5b1f6b22ed5c1daa8fb533d6a2129bc253584a67094c612924251f84a3b0946e128cc4cb789967132be1e5744cab879551327e264dc2497849270b0dc161582c220583e0904c160585db60ab68156c83ed802c3604b44078f89d1c05dbe08b78116e83edc094be0587c50ade9959c1e378bc6b078ce2f18c5e2d83c57176de2edb85db588b6a176ce22d985db18fb62176b63ed685dab8bb560969e12d3825a684a6f094d61299c253184a5b094ae0e92c252483a4709486129041d1b83a35252de4a59c4cab8b94f0728e2e4fc3c9e8b9370f26a124bc24938586e0b0ac1605a2ab7c3567178df091ac5e33bd463708b62f15c25b784b6b096ce12d8c25ad84b570969e12d2c25a384b43094deb89b8253584a6a094ceb0998253184a62094b612968252ba92560949e94938252583a4a0948e0e918252184a42252de4a59c4cab9294f1728e124fc249b8492f0925a1249c3c928586e0b0ac16138241b048260b02c435d886b303c6d218d20f194d2309c4590b6fc22de82dbb10b720b6dc16db42db60ab6a0b6d22ada02db305b650b6c842d882db095b600b69c0ed281da3143420d4da129a4353284a610f2da1e5943c9e859350907c120b81dac133500b69856d202da215b400b088435f886b703c7d218f20f1d5123885b7e0b6fa16df045bd05b79116f016dd82dba85b74216e416dc4adb805b6e116d416d9885b105b4e076940ed1889a106a7d094f21a9d425389097e0f2fa4a5f03cba899720f27a164d4241f0482e21afc0f5f41eba90d7221ad4435981e3b03c75218d443198ae2f10c5d0b6fc22de82dbb10b72216d416d982daf03b5a076ac56d482da705b4d0b69842d282da495b480b68c16d142da208b420b68222d00352684a490d48a129043ca6879450f27a164d42c330483e0905c16db0adb405b642b6c016d502c3205854 16 65535 6 63 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8940868b7bac7a067886788074cf7481734567316214566f56405640538b534153405301508a50804fc34d8941ef34f427f41d6a1b8710ac0432024701440005 0xeb6e1d6db78d541da706a3d094721a8d425188793d0f26a0e13afab703c6f078d60f19c1e3183c551d6de3adb875b588b6a1d6ce22d9875b1dd362076ab589bc5d3590a67174c60e93c1d2583a47074863a8fc351e8ba3b094723a8dc351a8ba3309462265bc4cb38394f0728e264fc3c9e899370f26a264bc4c93858540709c160f81e3e57478078e8371c0352604a40076d812da01db203b60094701a8d01db703b6a076cc12d8ab9ad593560769c1a8f41d1c83a35074621e4f43c9a858560709c1e4d035b6573681d6c81ad802c2a04e7e09cfa3f5b6dab283c7e118f40f1dad23903c6e078da0f1b07e3503c69b08d00f1981e3283c640d8c40f18436305645a078ac0edb41db483b65076c22e9e8253c8fa76094e23e9985d3283a4e0d49a1a9301d2483a450748412904252003a3e074641e5b43cb28794d0728a161581c270383e076dc12da81db303b62216b442d581da70fa6e174c42e9687d2b06a3d074720e8d41d188793d0f26a161581c270583e09cfc139f486be8fd75078fc0f1f41e3e06c7a078f21b1e01e3b03c75078e83f1c81e38d4470078dc231a81e3310c62218b40f1581dbe83b79076ea0edc47d3f0ba7d1f4dc129a45d3104a61174b43e958352683a490748a129043cbe879750f29a0e5142c3f0587c0b0ac0e1381c1f0ac789e8e00f172922c03c54948a144d601daa06a4c09480161501daa04c5021cf13d9c271b606b680d6c928d8269aa04a380d4681615025aa079340b0692cdb845b508b66946c40ed381d1c8793d0f26a0e1387f3f10e7a1fced419c826b703c7e158f40f1da623903c6e078da0f1b0363503c690d8d00f1981e3283c641f8c40f1864a3003b6d076d20ed941db08ba7a1f4ec129641d2706a4d0d4980e9241d2283a4209482129001d1f03a320f2da1e5943ca6839451325a264942c2a0384e0707c375bc6eb383c6f078d60f19c1e3183c5b078ae1adbc5db706b6b0d6d41ad9c45b306b630d6c41ad6c35ad06b57176ac0ed3c1da706a6f0d4dc129ac353384a63174c41296c5d2d06a570d4ac0e92c1d2503a470748c0e90c1d1b83a360746a4a5bc94b3899570729e0e51c349f8693d0d26e1e4d42497869270b0ada55bf3ab383c6f078dc0f1af323503c67078cc0f18f023103c5bb88b40f15c1e2b03b6f076d60ed9c1db183b5b076af549bc5d35d3267174c62e96e412b83a4f8e49a0e92c1d2483a470748a0e90c252083a3f074760e8dc1d199296f252ce2655c1ca78794d0728e0e5141c9f839371725e4a49c2c2b0384e0707c435d886b303c6d218d20f195d230bc459096da12da425b284b61214fc129e8453b04a72214dc129b47d3604a6a094d2129a0553304a65154c812988253084a605049c0e9281d2304a420f2da1e5942496879250b0fc161b82c360584e0906c120982c0b2725c074a83e93025240fa44094801613086bf10d6e078fa431e41e3ac4471096fa12de425ba84b71214fc129f47d3e04a7a094f2129e0453b04a75114e8129c8253884a70214dc129a8453304a624c49c0e9281d2304a42212fc1e5f494be07975132e4124b43c928587e0b0f8161b82c27048360904c160585ebf03d7d07aea435c886b50bd66078ec0f1d4863510c66178bc4317425a684b490968a12d04853f04a7a114ec129c8253510a66174bc0e9681d2b04a521149c12934452604a4a0949212920852304a451f48812908252084a400f29a1e5142496879250b0fc161982c2f058460b088120d82413058161f4d8129a07d3204a60564a8161b02c2a04b4c1f478128c02c1e0bb7c686b812d3025240fa44 16 65535 6 63 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0aad002c52cb9aeb7c7ad6aac83ac02a3a29fcf93b186b47b2e79c56d7260f260c05f07533045f538372e672bca2227163015821541118f10840f840371000d 0x21aec435981e3690c69078cbdd187c22c90b7e0b6f422dd82db910b6e0b6da56db02db505b690b6d02ad982db28ab640b6c416d842db00fa6d094d23e994253085a3d09472368d425188796d0f2ca164f43c9a8587e0b0dc161b01c23038360b05c160582da60583421afc435b81e3e90c79078ebf51c485bf05b7d2b6f816de82dbc85b78116ec16dd445ba05b720b6e216dc085b705b6a116cc16d887d3e84a791f4ea129c42d1e84a391b46a128c484bf0797d252f81e5d44cb90593d0f26a161f82c3e0586e0708c0e0d82c170581607afc0f5f41eba90d7221ad40f598863f05c7d2b8f8231d82e3a88c740b8e4171a8863303b76076ea42da885b303b5e216ba16d382da685b4c2b4ba0e9542d2684a492b48a129047d1e84a391f46a128c42ca6879450f27a1e4d42c3f05866070ac0e1182c1b058340b05c1605885b605b68156c816d802dac058640b0a80f5f486bd03d7607aea571f82e3e95c7c0b8f4231d82e3a95c740b8d4571981dbf03b7dee6d5e8d981daf10b5d0b69c16d342da605a4d094925691425208fa3d094723e8d425188594d0f28a1e4f43c9a8587e0b0cc0e1581c23058360b068160b82c0b15c6c158c80ed902da605834f0cfc435e81ebb03d652b8fc171e8563b05c720b8ca5719075bf10b7a1d6eddcdc81db285a4d094923691425208fa3d094723a8d425188594d0f28a1e4f43c9a8587e070ac0e1182c1b058340b05c160582eb495c6e218bc0edb485b483b65216c20ed14353684a690d4ca129843cb6879650b05c175bc2eb705d6d218de4319cae2f95c5d2b8afd515485b595b69076ce56d8cadb083b57076aa56d2c1da395a6f194d64299c653195a5f0d4ba3296c252c95a570d4aa3294c25288ca4b2b48e568fc1d1d83a37194664a5bc84b39295f0f2ba4a55c3caa899472527e0e4dc6497929270b08c160b82eb785d6e0bada231bc563688c67118ca2317c462b83b6f076da0ed7c45ad88b59116a656d4455a583b47114de1a9b4453584a69114ce1a994453184a61114be2296c452b88a53154962a91cad1f83a3b0746e328cc44b78796d112ce1e59444af889571328e4a4fc1c9b8c92f2524e161b81c360585e0b08c16058aeb795d6e21ad6235a886b388d662bac67b5882e2f03b6f216d60ed9cadb195b492b4de329ac85338ca632b4be1a974652d84a592b4ae1a954652984a512b47e0e8ec1d1b8ca33132de2659c4caf8795d132ae1e5544c9f839371325e2649c2c37038560b0880e0d82c17058161b6f816de0adba05b700b0e8139f8273e8fd6de2aca0f1b4ae3483c651f8c256df82dbd08b760b6e41adb82db686b6c0b6d416da42db40fb660b6ca56d902db105b610b6c016d68adab0ca7a094f23e9d825388fa66194ca3e938652105a3d094721a8d425188796d0f2ca164f43c9a8587e0b0cc161902c2b038460706c120b82c0b04e7e09cfa435f47eba83c7d1f8f20f1d4ae388fb7e0b6fa56df02dbd05b790b6f01add82dba86b740b6e416dc42db810b6e0b6d422d982db105b5a216ac3e9f8653e8fa6e094d23298825308ca5a1f4ac168f4251c86a35094621e5f43cba8593d0f26a161f82c3e0586e0b0ac0e1181c1b0482e0b02db91601e2a15b5c0b6b056d502da80585c1fcfc439e87f3b6d67209adc0f1b47e3483c652b8c256df82dbd0ab760b6e43edb82db695b6c0b6d416da42db406b660b6ca1ad902db105b610b6c0329e87d3b04a591f49c329082d1e84a390d46a128c43cb6879650b27a1e4d44c96899250b0fc161b82c36058540708c0e0d82417058161bade3759c363786c6e0d8d6231a8363386c660d8c633188362d8cc5a0d8ae1b1581db795b6b076ce56d8c6dad83b570769e0ed34353784a6b0d4ce1298c252d86a570b49e169382d2686a3f0d47c0e8ec25198ca32252de4a59c4cab8694f0f29a1a51c34a29293f0726e124bc6496869270d24a161582c270384c0905df95bfe2b383c6ff68d60f19fca31f645b078ae16dbfa1b705b6b0b6d416d9f99b305b630b6c416d6c2dad05b57e46adc09bc6535ef267194c63296f612b95a4f074960e91c652185a3f0b47a168ec251c85a37d646a168cc25189296f252ce2655c94a7839470b27e164f42c9b879351925e4a49c2c37058560708c0e0d82c170581621aec435981e3f08c7a078ec431c81e3703c6d078d82b1a81e348ac68078cc0f1941e3210c62078c3751801e2cdf458076da0eda41db283b61076b23e9b425348fa65094c2369341d2483a45094821e5b43cb28794d0728a0e1381c1f10d6e076dc0ed38351e84a390d46a128c43c9e879350709c435f886b703c7e078fa0f1f0463d03c79118f00f1d81e3a83c74218e40f1c7423803c6e118d40f198863103b7d076f20edd41db88fa7d094f23e9d425388da4d074920e91425209097e0f2fa4a5f03cba899720f29a0e5141c270383e11ade2359c1e3783c6d078ce0f1941e3183c5b078ae0ed9c1db303b65116b622d6845ab8ab560769e0ed38453788a6b114ce2298c552d8aa570749e0e92c1d2383a431147e1a8f4451d84a391146e1a8d4451984a31112de2259c4cab8394f0728e224fc3c9e889370f26a2e4bc949385856bc8c83adf2f1ac03d6e218dd791781dae83b59076aa0ed44352e84a590d4aa1294669228795d0f2aa0e0f85dbe04b4c174901a91025a606a3c174601613086b790d67078de0f1b41e3583c67078ca0f16c1e2b83b6f076dc0edb729addd35ac86af8cd581da783b4eb44de2e9ac85338ba63174b73095c1d2783a4b0748e0e90f111f86a3d17476128e7091b86a3517466128c494b790967132ae0e53c1ca39293f0f27a4a4dc3c9a8b92f2524e161581c2703c5d078aa3adb445b508b661d6ca0ed7445ad03b56076aa0ed501c270583e 16 65535 6 63 11 2047 19 524287
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa81a786a584a501a20686b78680868086017a977a807a807786778077807505750073045e2a5d815d015b045b005b005a025a005a005902472433a710c60021 0x10e0289e23801d1a02a590092700a9344300a0225900d258049204280a210051364b806a54054b20124a00d248830140362fa7d16c0d8ae9d45302daf832d6c0b6ae0cb53025a7812d1c0968603a5f4e12d80e95d344a603a4f0352580e91c0747e05a3b01d1b8328cc092be0495b024ad01255c152ac04953024a783a5380929a0493f0649f0124ec0926e04933024990124bc0d25c0492d04c2f82615c1309e0684704c1f8160dc1305e038270240f81207409034048170240b01e0550402897244026b70135b40b8da05c6502e2e8331640b8aa0cc514c134a58984074ba0da5901d2a81a944092d204961024ae80e564092aa039510249a81e1740f0aa05b6c01d360369801b2d8039600b436244d3009688902380249c05a0d0154b80aa5402494036491288be9345b4922ba3d14c0b6be0cb5b02dab832d4c0969e04b47025a180e97d1c4b603a574692983692c0747e05a3b01d1b8328cc092be0495b024ab81254c072960493f0249d8124dc092660492f01c9580e49c130be0985704c2782611c1307e0583704c1780e09c0903e04817428a201a5111448883144024940364910e25003924420a601a5100d69e8834b035a3a18d0c0b49e0ca4b02d2383290c0947e04a370251980e53d0a29603947418a180e4fc0d2760393701c978164ac0724e0c92303c2781e12c0f08e0784303c1f81a0dc0f0660782f02c1581609c0f0460681f01c0b81e04c0b8be0cc5b02e2b83314c074be8b25b01d2ba2494c0749e05a4b01d2383290c092be0495b024ab81254c0929e0494b024a381250c0926a821340249780e4ac0724e0785f03c2d81e15c0f0a60784f02c2581611c0f0860782f01c1381e08c0703e04817024098175bc19ad605d67066b180edbd466d603b67509b180ed7c0b6b603b57065a98129bd404dc04a6b0253381298c094c404a5f0252d81295c094a604a454c9220128fc0947a03a3b01d1d00e8dc0746c04a35024b7a545b8092d60496a024b382a598092c604962024af832578092b60495a024ab816558092a604952024a2a305100927e0d93e0249e80e4bc0725c0392d04c3782619c130be0585704c1f80e0dc0905e048270240f81207409034048170240b01e0550202805c5faf22d81715eb68a75a25fab12dd4095e624a72f24f02d2581691e5c4872615f910adc7455e262a71214f02ca581651e1e286ca1355b897ad04ad4824e8012304c2f82615c1309e0584704c1782609c1303e09817 16 65535 7 127 11 2047 21 2097151
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x820040616000700007ec2bee11c368c1415acba7eb0ff807e823d049e408f102718e38809c008e000700038001c000d8105e9b27500ec9c318a128c07c302630041e0004 0xbe23803a34069380b9341683408a6404928069200aa64bb15c069540692c0492403b440ba4c049280592006c5f06c5b06c5706c5305b5fbf35b05b57bd35304b4f05b4706b4303a5fbc25b03a57ba25303a4f06a4e03a4706a4306a4203a3f05a3b03a37b92330695f0695b0695a069570a95606953039470693f1093e0593b0593706933069320492f0492e0492d0985f098570684f068470983f058370982f038270681f0681d068170781505d6fc956b05d67c756303b6fc636b03b67c436303b5f05b5b03b57c33530ba6fc226e06a6b0aa6a0ba670aa6606a630da620ba5f10a5e05a5b05a5a05a5705a5606a530da5204a3f04a3e04a3d0696f0d96e0496b0696704963c01620695f0495b059570495306945b81440393b0393a04939039370393604933049310392703926039250986f098670985f058570983f038370682f0782d09827078250481f0681703d6e03d6d05c5d0cc5905c550cc5103a6d03a6503a5d03a5903a5503a5104969049610495d049590495504951049350392e039220785d078550ec5f0ec5b0ec570ec5305b5f0cb5b05b570cb5303b4f03b4703b4303a5f03a5b03a5703a5303a4703a3f03a3b03a3703a330495f0495b04957049530494b0493f0493b04937049330392f0392e0392703923039220985f098570984f098470983f058370382f038270481f0481705d6f0cd6b05d670cd6303b6f03b6b03b6703b6303b5f03b5b03b5703b5304a6f04a6b04a6704a6304a5f04a5b04a5704a5304a4503a3f03a3e04a3d03a3703a3503a3303a320396fb616e0396b0396a039670a96603963039620395f0c95e0395b0395a0395705956039530395203945b51440393703936039350392f0492e0392d0986f098670985f058570383f038370482f048270381f0381d038170781503a580fa4408b78ae37005b6810b6003b4cb334803b4408b401283c03a580782c10b500ab78ad37005b6810b6003b4cb134803b4410b40b024803a440494806944168441283cab254aa25403a44ab359aa3510694d069450392e03922a904e09842ae569ad56103b6d03b6503a6e03a6d10a5e05a5a05a5610a52ac245a824403a3e03a3a03a3603a320696d06965069450393e039320692d0492906925049210782d0782503b5f03b5b03b5703b5310a5f10a5b10a5710a5303a3f03a3b03a3703a330695f0495b0695704953069450393f0393b039330692f0492b06927049230985f098570383f038370982f098270481f0681705c5f12c5b05c5712c5307a5f07a5b07a5707a5307a4f05a4b05a4707a4307a350395f0395b03957039530394f0394b03947039430392f03927039230685f0485b06857048530684f0484b0584704843068350682f06827048230381f0381b0381305d6fb256b05d67af56303b6f03b6e03b6b0ab6a03b6703b6603b63a736203b5f03b5e03b5b05b5a03b5905b5803b5703b5603b5310b5203b51a635003a6f03a6b03a6703a6303a5f03a5b03a5703a5303a3f03a3e03a3d0696f0496b06967049630695f0495b0595704953069450393f0393e0d93d0392f0392e0392b039290392303922049210986f098670985f058570383f0383e0783da503c0383703835038320382f038270481f068179c25403a4404a380da349817c089748e1540693c049380d934049308b01406a549716c0a9640d95c0a9548a014a23549a25404a380da349617c0a9748d1540693c049380a934049308901404d6e04d6d03a5d03a550496a089660d956049550c94e04942049350692e0492d0481a04816089640893c0493088014 17 131071 7 127 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdd7f51bea07d40f595eb03d6076d0ed03b692ffbdb529bed02d5fa2bf4076a0ec0591224772e6a551ca61124a20123f046a50aca0b2a10180470002 0xb8dc10c620262f043148216dc10b6201da6816d280b68c03b450853702a9a8154cc10a6205d2f01a958214a403a4e01d268168f80b47a0c96a084b30165380929205942024a0ae44f8192641092e0349681a4b0092520692506491012484092400984d02c2281e0b40f04a0981d04c0a81ad51b82b8d913c6c096012481ac02806c56025208328e409462069496e0a0b6c4e5b02620783d03c1a822968114ac0ba4e6c92102e8f8194640695a034ab02e539b02840b93e064990124b80925a0781d03c0a81a9100d69e06b47055a181693c1149605a47055218128fc0946e04a33054a782252c1128e0a94305c9f81a4ec0d26ed613305c978164ac0b24e0c92303c2781e12c0d08e0783f0341b81e0cc0f05e0582b02c1381e08c0f03e0781b03c0b81e04c0d8be06c5705629816d7c116b605b57055a9812d3c0968e04b430552f82296c114ae0aa5305d2781a92c0d48edd24305d1f8168ec0b46e0ca33024ab81a558092aa0494f6d0a70125340927e0c93e0249d8124dc092660493202497b5c4b8092560492702491812488130be0885704c2781a11c1307e0583704c1782609c0903e0481d0240d01205c0902c078156a80a01b1640d8a208a5a0452b01a9380d48410a3e08519012568092ac0694e034a10424f8212640692e0349681e0740f02a04c5f0262f0131740d6be06b4f035a581ad240d68606b4102d2f81a9780d4b606a5902d2b81a94c0d4a410a5102d2782292c0b48e0aa430251f8168dc0d4660695f034ad81a5640d2ae06953698a882a53c1129608947054a181a4fc0d27606937034998424bc0b256059270849181a17c0f0ba068570342a82613c1108e0683f0341b8260bc0b04e0981f04c0b81b17c0d8b606c5703629816d7c0b6b605b5702da9812d3c0969c05b4702da181ad080d4be06a5b0352d01a95c154ac06a5302d238128fc0947c04a3d084af84256c212ae10953034a781a52c0d28e0694302c9f8164ec0b26e059330349781a4ac19252069270349181a484130be098570342781a11c0b07e058370341781a0b40d04e0782504c0f82605c0d6a8cf13c0f4960124819a02810a5a05d2b02e9399e48405a3e02d19022568112ac0b94e0f4a10164f80b2640492e0249681e0740f02a06a44035a7842d2c0d68e10b4302d2781692c0b48e05a430251f8128dc1729e1094b05ca384250c1727e0693b0349bb344cc0b25e0592b02c9381648c0f09e0784b03c2381e10c0f07e0683703c198160bc0b04e0582303c0f81e06c0f02e078130362f84316c0d8ae10c5302daf816d6c0b6ae05b53025a7812d1c174be10a5b05d2b84294c1749e06a4b03523b4090c0b47e05a3b02d1b8168cc092be0495b024ad01255c152ac04953024a787a5380929a0493f02c9f0124f40925ece12e0249581249c092460492204c2f82615c1309e0684702c1f8160dc1305e098270240f81207409034048170240b01e0559802806c5f86a2d81b15e168a605b5f839ad816d5e086a604b4f02da3c08d0e004befc25b7c12bbbc94dd449e06a4b03523b8490dbe47e05a3b02d1bb788cc0d2be0495b6a0ad01a55da42ac049530349fb444f8092760593702499b2c4c80d25eb812e0249581a49c092469912204c2f82615c1309e0684704c1f8160dc1305e098270240f8260740d02e098150452601a9201748806a405f8aa0125200d28804a345f0a2320d200768810a6c02d3202e9300d4900ba44035202f45502d0880bb7c045ba01a8f00947004a34035182f05500925006924034aa02edf0156e8c52540351e0128e00946806a305d0aa0124a00d24803c6405db6016d900b47804a380251a0168c1722a8049280349201b5b80dada05c5d0862c817154178a20ba6905d3080e974094b203a550252881a5b40d2ca0395d024ac80e554092a20693503c2e81e154112b40895605c9f0324c80925c0492d04535022998174bc0ca520251f0128f40d2dc0496d024a2b04510072740393605c930124941127806930 15 32767 6 63 11 2047 21 2097151
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b8333121f243c0809cf62d936b1836186c301840af065d82ba05720a36c4584880d1002143304a5b14ae215422a0250109c11380248a268c4c00026 0x4938e325c06a5404928069240ad69ff5610ab6e03b6d03b650ab6203a6603a65fe25e06a5a06a560aa5210a4e05a4a05a460aa42fd23e0aa3d0896a089661094e10942bc13e9c1320892e0692d0692c04929069250892204921049200782d078250981d0981510b4e0bb4203a5e03a590aa5203a510895a089561094e0b9420392e039220981d098150bb4103a5e0aa520895a089561093e0b9320392e039220981d0981503d6e0ad6d03c6e06c6d06c6c03c6903c6503c62fb461fa46003b6e05b6d05b6c03b6903b6503b6210b61f936003a6e03a6d03a5e03a590aa5203a510396e0696d0696c03969039650396204961049600895a089561093e0b9320392e039220386e0786d1686c03865038620981d09815ec36c06a6406924e636003a440692406a4410b4e10b42bb12e9b1220981d09815e325c069240492cf7569f656103b6d0ab6a0ab6603b65eb35ee535210b4e10b4203a6e03a6df525ef425df325c06a5a06a56f225506a54e225210a4e05a4a05a4610a420aa3e0aa3d0a96a0a9661094e10942ba13e9a1320692df112a0492904928f01260692506924049210782d078250981d09815e3344ec260e34580495806954ec56806a5406924ee56a06d660bc51ed36e03b6a0ab6603b6206b5e03b5d10b4e03b4a05b4603b4203a6eeb26206a5a03a5903a5603a5103a3603a350b96a069660694e0b9420393a04939049380392e0692d0692c03925039220383d078350981d06815e636003b440aa44069640693c03b4410a5c04a5404a4403c5c0695403b44e656006b5406a34069340395806954e325c10a4c05a44049280782406d6ee9562e8451e736ee536203b5d06b5a06b5603b5506b54e426e0aa6a0aa66e226203a5e03a5d10a4e04a4a05a4610a4206a3e06a3ddd16a069660694ed01420693e0693d0693c06935039290782d078250981d0681510b6e03b6a0ab6603b62e035e06b5603b5205b4e03b4d03a6e10a6205a4a03a4903a4603a4103a3603a350b96a109660594e059420393d0393a0493904938039360693506934039310392e039220383d0383a0383607835168340981d09815 15 32767 6 63 11 2047 20 1048575
def cc_39_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xaace4d10e64092d0a95824ac02540512308900446060a32e3446160ace793e5279cb3c0199c88cb065325294094a00a1083f231f800f60c5154270309d384e00014c0001 0x22da8116cc10b5e085a900e9b8094d404a6601d310429780b4b405a56085294809163e48806a3e0351e82a5b8152c406945698a201a4f40d26a0692d01c9481a494072420782d03c128135bc09adc04d6d02e3782b1b80b8da05c6c0363582b1a40b8ce05c650563182b188218c32146002e2f82316c0b8ae0ac530553780e9b40d4d60aa690353380e994154c71e2610552f82296c114ae0aa530852781692c0b48e10a43034b782a5b81b2da0695f054af01256c092b204953054a90125440d29e0494b02ca381250c0d26ad2134034978124ac0d24e0492304c3781e1b40d0ce0786504c2f82215c1309e0584704c1782609c0903e0681706cae0365522c278039348e1aa0128e01b4691a1548a8a600e5100d2780393801c9a0124c01d4b80da54024940364902149804a4406e2f816d7c156b605b57065a9812d3c0968e04b4305d2f82a96c154af1a25305d27c6492c1748f1824305d1f8168ec0b46e0ca33024af81256c092b404957054ab01252c0927e0c93e0249d8124dc092660493202497b044b8092560492702491812488130be0985704c2782611c1307e0583704c1782609c0903e048178b12202edba2a6c405b5a02dab02e9b8074d403a660353102e9780b4b405a56065290128f80947a049450249c8124c40725a0492901c928124841307a0983503c1681e0940bade0ad6b02eb383358c176de0ab6b055b3c6cd8c176be05b5b02dab832d4c094de04a6d025358129a8094ce0aa660253281297c194bc04a5b0252b81294c094a404a450251fb008f80947604a37025198128c8092de0d96e024b681257c192bc0495b024ad01255c0b2ac04953024a90125162e2880493f8a09f0124ec072740493701c9b0124cc092640492f024970124b4130de0986704c2f81615c1307e098370241781209c0903e0481d0240b81e0540bade05d6b02eb381758c196de0cb6e035b582ada8196ce0ab66035b1836d88096be04b5e025ae8429bc214d610a670853181697c0b4b605a5702d2981a8fc0747a0ca3b0651c8328dc0746a06a3306d1881a5bc1b2dc0496b034b381258c192c40495b02cad0125640b2ae05956024a98125440d28ad114402c9b8164d80b26a0692f0249581a49c092460986f04c3381617c0b0ae0683f03c1e8260dc0f06a0982f04c1381207c0d02e05d6e086b1042da8176cc05b5e02da902e9b8114d408a66085310169780b4b403a5602d290128f80947a1096e024b10125159c288049390249880e4b40925203925024908261740b0aa0782d03c1281717c0b8b605c5702e2982e97c214b60ba570852981693c0b49605a4902d2381690c214820495f024ad81255c092a60494f024a581251c0926acc134024978124ac0924e0492303c2f81e16c0f0ae0785302c2781611c0b0860782f03c1581e09c0f0460481f0240b81204c0bade05d6e02eb581759c0bac610d6205db7842dac176ce10b6302daf816d6c0b6b205b5702da9842d44094de10a6e0253581299c094c604a620252f812974094b604a5a0252b816958094aa04a45659220128fc0947604a37025198125bc212dc0496b024b501259c152cc04963024b101257c0b2bc0495d024a28124fe2227c0493b01c9d0124dc0726c04933024990124bc0925c0492d04c3782619c0b0be0985d02c2b8161541307e098370241781209c0903e0481d0240d01205c0902c078158800a38c9700925006924036b701b5b40daca0ad620862881ad980d6ca06b5e055ae842d380969405b46055a102a9a5ee4c2ee25d0352a80e8f61c47203a350551881a5b40d2cc06965034b201a53821284049390349727c4880f07a0783504c0e81a0553c2600692c0249001b5b415ad406d66036b28431440d6dc06b6d035af02ad742169c04b4a02da3042d09fe4d2f62610352cba49440747b0c23901d1ab888c40d2da0a96a034b301a5940d2c80694e084a102a4e80927204938034972744880f07a0783504c0e81a054092710925c0352a0124a00d24805c6e02e36817194158c405b6602db2c28d780d6ac0ab5202da702ad340747b0823901d1a82a8c4112d40896602ca70165081127c0693d0349e0124e40d26a08932024988124c17e25c0c92204c268161140f07a0783504c0e8260557c2780692c024900171b4158d405c6602e32813178218a405b6e02db6c18d780d6ac10b5202da702ad340b49210a4101d1ec148e40746a10a31054b502a5980b29c0494902ca10125040d27a0c93a0249c8124e02126c069350349a0124c57a25c0c92203c1e8260e82106c078350b41a0260741302a04a5c0249401a4900dadc10d6a036b30435880b8dc10c620262e842db8156d40ab66085b1012d78096ba0ba5d0352c81a955d04a205a490852080e8f60647203a35085188125a80d2cc0594e024a681a530092720692e024910261740d0aa0984d02c2281e0f40f06a0481d0340abf55b807ada03c5d80a2c81b154078a203b5d085ac816d54076a20aa6a01d3480e998074c203a5601d2a80e939ce48403a3e0851902a5a8152cc0395d01cad012564092b003956034aa81a550072a21093e05c9900e4b8072440385d03c2a8260741302a0692c 17 131071 7 127 11 2047 21 2097151
def cc_39_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x98c0cba1a5a07290893034980248092400918148c02460121838e453ef09ce52c5c3516327a213b0499094c802640130048d95366115ea8953437270aa200c9006000006 0x352a504d51e24a93f23c025184f85500d26805a480852001a5700b6d010b60791aa4f095009478f0154034964e04812e2d80d95c084a60165122c2793501402caa4dc5127225934014024944dc4926a488049289a0924e8d5009471382344b0be0425b00b2c9361548a8a601a4f26602805d6f056b581759c21ac603b6f01db682adac156d403b67055b300ed94076be10b5e02dad80ed5c216a610b5201d3780e9b8074da10a5f0852f01696c0b4b405a5702d2b04294c214a54e245a392202a8fc1547c0aa3d958b782a5ac152cf1b163084af81656c0b2ae10953778a2b104fc072760393750899d0c4bc1b25b3d12b02494cec49c1b24b32123024908261bc130ce0985f02c2b8260fc0706e0982f03c1682609c0f04a0981f04c0b81717c0b8b605c5702e2981e97c0f4b607a5703d2981693c0b48e05a4303d1c80e57c072b60395701ca980e52c072920394701ca180e5040725e0392b01c9384217c170b61085705c2981613c0b0960584702c2185a0d40f05e0782b03c1381e08c0703e0381b01c0b80e04c0bade05d6b02eb381758c076de10b6e01db580eda8076ce0ab6601db180ed88076be05b5e01dae80e9bc074dc03a6b01d3380e98c214c403a5b02d2d00e964074ae03a5601d2980e9440746e03a3601d1a8425bc172d61096705cb181657c0b2b60595702ca9b7c5140727e0393d01c9d8124e40726e0d93501c9980e4c40725e0392b01c9380e48c130de0986702c2f81615c0707e0383d01c1d00e0dc0706c078359801a00e0bc0704e0981f04c0b8175bc0badc05d6b02eb381758c21ac403b6f085b7042dac076ce10b63085b100ed7c076ba05b5b02dad00ed5c0b6ac03b55085378429b8214d60aa6a0853382a998214c610a6201d2f80e978074ba05a3f02d1f0168f4212de0c96b084b383258c0b2be0595b02cac81655c0b2a6109516f0a2b0c4fc0727603937064998424bc1b25a0c92b0249484249c1b24a0c923024908261bc130ce0585f04c2e81615c0b0aa0983f01c1b8260bc0f05a0982703c1282607c1302e06d6c01eb401359007ac12a26801d320125600d2a92925801d2a4a0da0076c803a6c0253400e9900d4c12c2440249401a4925248806924951b74a0d88094dc03a6a01d33012988214bc05a5a02d2b0429480d47c06a3d034a281a4f40d26a0692d01c9481a494072420782d03c128135bc09adc04d6d02e3782b1ac0b8ce10c6302e2f8171741b8b610c5902e2b8171540d8a60dc519693782a9ac154cf2b2630352f80e9741b4b72725906d2b80e9540d4a60da510852781692c0b48e10a43024b582a5a8092d206967054b301258c092c206957054ab02a5540d29e0d94e024a581651c09286109420349a81a4bc1b25c0492b0349381248d402440986f04c3381a17c0f0ba0985703c2a82613c0b08e0982f04c1381207c0d02e08c5702daf822d6c0b6ae0ab53025a7812d1c096860aa5f0452d82295c154a60aa4f0552582a91c154860ba3f02d1d8168dc194660495f024ab81254c092960493f0249d8124dc092660492f0249581249c092460985f0442b82613c1308e0983f02c1b8260bc1304e0481f0240b822da8116cc0bb5e065a900e9b80d4d408a6601d3102e9780b4b405a56065290128f80947a0a96e024b1012515ae288049390249880e4b409252039250249081e0b40f04a05c5f0462d81715c158a60aa5f0452d82295c154a60ba4f02d2581691c194860495f024ab81254c0929e0494b024a381250c0926ad5134024978124ac0924e0492303c2f81e16c0f0ae0784f02c2581611c0f0860782f03c1581e09c0f0460481f0240b81204c0bade08d6b02eb382b58c156de08b6b045b382ad8c176be05b5b02dab832d4c094de0aa6e0253681299c094ca04a630253101297c094b604a5702529812915a848804a3f0251d8128dc0946604967054b3012594092be0c95e024ad812568092ae05956024a98125480928b251440249fc904f8092760393a0249b80e4d80926604932024978124b80925a0986f0443382617c0b0ae0983f04c1b8120bc0904e0481f0240e8120680902e0481603c0ac8c0500b6be04b5b045ab82ad4c154be08a5b0452b82a94c2147e10a3b0851b8428cc0d2be0a95e024ad81254c152a4069450349f8124ec0d26e04933034978124ac0d24e0492304c2f82215c1307e0983a04c1b8420d81305e098270240f81a05c114b408a560851f0428c80d29a06945 17 131071 7 127 11 2047 21 2097151
def cc_39_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1e04dc66415afe456f2037801b70ad194595f28689165a7b2035901609865963182130b896044a02250010c3886003f0807b003c001a080b04020701000040802000002 0x175bc0badc05d6d02eb38175940bac60ad6202db3816d980b6ca05b5f02daf02ad74154de08a6b0453382a98c0b4be05a5b02d2b81694c1147e03a3d0551dd7c8e41546e03a350451982a8c4152de0896b044b382a58c0b2be0595b02cab81654e0e28a0893f0549e82a4ec092720a93706c9a8224cc09262c912f06495ac849c192460986f0443381617c130ba0585702c2a8220fc0f07a0983703c1a8260bc1304e0981f04c0b842db8216c405b5e02da90169b8074d403a6602d310169780b4b403a5602d290428f82147a05959084a8c145159027ab0135034968124a40d24a0492103c1681e0940b8be05c5b0562d01715c0b8ac05a5f02d2b81694c0b49e05a4702d2181e8e4212be0a95b054ab84254c0b29e0594b02ca481651c0b2861094103c9781e4ac0f24e079230842f82a16c150ae0c85302c2781612c0b0920584702c218421042d06a0782f03c1581e09c0f0461681f0640d85a05c1902605d6f02eb68175ac15ad405d6702eb30175940b6de05b6e02db6816d7c0b6bc0ab5d0853782a9ac154ce10a6302d2f81696c0b4b205a5702d298429442147e03a3d0851dd748e42146e03a35085198428c4212de0a96b054b383258c0b2be0595b02cac81655c0b2a610951820a28424fc1b27a0c93b0249c8424dc1b26a0c93302498b1c4bc19256af127064918261bc130ce0585f02c2b8260fc0f07a0983a04c1b8420d80f06b5c03404c1782609c1303e0981701eb7d5d5b807ada05c6f0563581719c218c603c5f01e2e80f16c218b203c5702e2a80f14c078a203a6b0553500e9a4074ce03a6601d3180e984074ae03a5601d2a80e93c0749c03a4b01d2380e90c214852d16f054b582a59c172c60395f01cae80e56c092b20395706caa80e54c072a21094f02ca581651c172870013501c9780e4ac0724e0392304c3782619c070be0385d01c2b81e1541309e0584701c1780e09c1303e0981701d2b00e8f8214640694d034a280edb4076cc03b6501daf042d48074dc03a6d0852f0169680b4ac10a52ac922d60911fa28a0692d0249481a494092420782d03c128175bc11ad605d67056b180edbc156dc03b6d01db380ed94156c60ab6201daf816d6c076ae10b5301d3380e998074ca0aa5f0852f01696c0b4b405a5702d2b02294c154a40aa3fab91f02a8f4152de0896b044b382a58c212be0595b02cab84254df828ac613f01c9d80e4dd462660892f0549682a4ac092520a92706c9282248c092420986f0443382617c0b0ae0983f01c1b8220bc0f05a0982703c1282607c1302e05b5f045ad822d5c156a603a5f01d2f00e96c074a60aa5201d1f80e8ec0746e03a33054af82256c112ae0a9537c8a28424fc172761093705c9980e4bc072560392701c9182617c110ae0983f04c1b80e0bc0704e0981f04c0b82316c0b6be08b5b02dab82ad4c0769e03b4e01da580ed1c074be03a5b01d2980e93c0747e03a3b01d1b80e8cc152be0895b044ab82a54c1529e0694d054a582a51c0d28a0a9430849f8164ec0b26e0b93301c9780e4ac0724e0392304c2f82215c1309e0984704c1f8160dc0705e0382704c0f82605c0d8be0ac5b0462b81b14c0b6be0bb5b02dab81ad4c0b69e08b4b02da382ad0c0d4bc0395f01cad80e55c072a60394f01ca580e50c0727e0393b01c9b80e4cc0d0be0985704c2782211c1307e0583701c0f80e05c0b8be08c5b02e2b82b14c074be03a5b01d2980e93c0749603a4701d2181257c092b604957024a981253c0929604947024a18124d40725e0392b01c9380e48c130be0885704c2781611c0705e038270240f81205c0f8be07c5703e29816d7c0f6b605b5703da9816d3c1169605b47055a180e57c072ae0395301ca780e52c072860393f01c9d80e4dc072660785f03c2d81e15c0f0a60a84f0442582211c150861083f02c1d8160dc170661682501c0f80e06c0702e0381301eb780f5b815ada03c6f01e370171b40b8d803c6b01e3480f19c078ca03c6301e31043186aa8c005c5f0462d81715c158a603b6eaa1b600e9bc074dc03a6d01d2f80e978074b603a5901d2982a948074a203a4f01d2580e91c074860396f01cb70365b6a62d80396b01cb480e59c072ca0396301cb1012586a42c00a95f044ad82255c152a61094f02ca581651c17286f813501c9780e4ac0724e0392301c3780e1b80f0db5106c01c3380e194070c40985f0442b82613c0b08e0382f01c1382607c1302f421280349200edb4156d40ab6601db2842d382168403a6e01d368429380b49405a460852102a8f81547a0aa3ca78aebc85568a25b411299e092ce84841305a09825034aa01a55015ad003d6002dae00e970154a00694ca582e01a5702129805944a480a00f17c0b6be0ab5b02dab842d4c0b69e05b47085a180e97c154b60aa5a01d2b82a9581549603a3f0851f0168ec0746e10a33085194b057c152b60a9578e0a9d3453c0d29b4c14ba50a381a516902861093f02c9d8164dc21266c512f01c9580e49d442460985f04c2b82613c1308e0983f02c1b8260bc0704e0981f04c0bd18972524794012803492514d50174f944254941260128f27e27006934a112e01a5528048939124 17 131071 7 127 11 2047 21 2097151
def cc_39_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb350a8aba45198af8ab88906831874ba68ef674658fa4dec4dc04bc83c7e3ac63a8138882af72a8128882802280024cd24c024812480224914b7073606c1001b 0x8c6a0463300edb80b6d405b6601db1022d381169a06a3d0251c81a8d4094620793d03c9a8161b80b02c05c6702e33017194116de08b6b045b3822d8c1169e03b4d045a5df8d241168e03b45045a1822d04114de08a6b0453382298c1149e06a4d045258129241148e06a4504521812906de47e0ca3bb511b8328cc112de08967044a781e5341128e0794504c9f8264dc1325e0992702c37016058218dc10c6202db700eda8076cc05b62085a7042d36dc49b682450351e8128e40d46a04a3103c9e81e4d40b05c05c6f02e370171b4216de0ab6b055b3842d8c2169e03b4d085a5df0d242168e03b45085a1842d04214de0aa6b0553383298c2149e06a4d065258129242148e06a4506521812906da47e0ca3bb391b8328cc132de0996704ca781e5341329409947084a301e5140f2880993f04c9b8264bc1324e0586602c1f0160b821cfc03e7d02ebf0235e80baec10d7201eb700f5b407ad803d6a02eb48435a007acc05d6502eb200f58807ac203d60055bd00ede4076ec03b7101db300ed94076bc03b5d01dae00ed64076aa05b5201da8842d40074da04a6906d3280e984214ba04a5902d2a8129442b48a0396d03cb281e5740b2aa0587e02c3b00e1b8070d80386602c3200e0f80706c0582e02c13016058218a005b58085a802ad300b0780583402e370431880b8bc0ab6a055b3016d380b69205b42085a081a9740d4aa10a4d02d2281e5340b28a0586e02c330161780b0ac0583e01c1b0160b80b04c0581602f3f0239e80bcec10e7201e3e82b1e8158ec03c7502e3700f1b4078d805c6901e32817188218c210c6001dbf00edf40b6dc10b6d085b6016da80b6d205b6802db3016d940b6c805b62085b0842d82f26ab78354055a702ad34214da04a6902d32812986e24aa0da3d0251c8368d4094620796d02cb281e4f40f26a0587e02c3b0161380708c0583e02c1e0160d80b0680582e02c13016058078de10c6e0863580f19c218c610c62085b7842db8216d608b6a085b3822d98216c610b6202da7816d380b69a10a6f0653584299c194c615a4f01d2580e91c1948610a3f0351e8328ec0947210a370351a8328cc094620996f04cb382653c0728e0993f03c9e8264dc0f26a0992f04c938161b80708c0582e02c0b042db00b6d005b64085b00160f00b06804e7e0273e8175f811af405d76086b90175b80bada05d6c06eb50175a421ad005d6602eb28175900dac405d61036b000edb6ea6d203b6506db080ed740b6b203b55085a882a9e8094f20aa760253882a998154ca05a5e0352e81a970094b205a5502d29012944094a006a4506d1f0328c80f2da0796503cae8165540b0fc0587602c370161b00b0cc0586402c1f0160d80905c0582602c0b01b1bc198dc06c6b0363501b19c118cc06c6303631042dbc216d610b67085b181ad3c0769a06b4b065a481ad1c0768a06b43035a081a9bc0d4dc04a6b0353381298c194c405a4702d230169140d47e04a3b0351b8128cc132de09967034a781a5340d28e0794504c9f8264dc0925e06927024175c8db00d6c810b5c02daa0128e00d4680583c02c1a01b5bc1fad606d6707eb18171bc0b8d605c6702e3181317c098bc15b6f085b5842d9ee26c60fb5f035ad81ad5c1f6a605b4f02da5816d1c0b68606a6f025358329a80d4ce0fa660253181693c0b49c04a4b0252481290c0b48404a410351f83e8f80947606a37025198328c8132de0996704caf81a55c0b29e0594704c9f8264dc0925e0992d034938264940b0dc0586602c2f0161580b07c05836024170160980b02c08b5c035ac02ed500d6a004a580352a012d12dc8b003c5405dae01ad60176a806b5003caa0160d00bcfd6f67a02f3b5b59c8078da05c6901e328571842b6fc0ab7a055bb036dc80b6dc0bb6d05db6016da80b6d205b6802db3016d940b6c805b62035b081ad800969c04b4d06d3f0329c80d4da04a6902d328129840d4aa0fa5401d250129240748c04a4101d1b00e8d40f2da0596503c9e81e4d40b0fc0587602c2700e1180b07c0583c02c1b0160d00905c0582602c0b0160f0118f16647001e2e5ad160078a808c50094a60161300f2780583c0563c5951c0078b96945801e2a043142d06b003b540252c01a9500f2a81294c02c2600ed52cccf165670085b6016da00b6c810b60b21aa0160f00b06805e7eb533d0179dacece403c7e0563d00f1dac68e403c6e01e3680f1b00b8d403c6902e3400f198078ca03c6402e3100f184218c003b6d01db480ed94076c203b4e01da681a9b4094d205a650253081a9540749c0ca4d01d1f00e8e40746404a3103cb68165940729c0794d094a600e514072840587e02c3b00e1380b0980384601c2200e0f80706c0482e02c130160580bade05d6e02eb5df55a80bace05d6602eb1ded58af46de10b6b085b3ddcd8c0b6be03b5d02dad816d640b6ae03b5502da9dd8d46e84de0ca6b0853383298c0b4bf7325d02d2d8129640b4ae05a5502d29812946e048b6c23f0651dd888dc194660996f04cb381657c0f2ba0595702caa8264fc1326e0992f04c938161b80b0cc0583e02c1b0160b80b04c058160451e0175b815ac408b6a045b3016d780b6a403a6e02d35016998074c405a5e02d2d00e9580b4a5602450ad220228f81147b08145034968124a40d24a0492104c2e8161540f05a07825 16 65535 6 63 11 2047 21 2097151
def cc_39_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc9ab851b411aed5a7dc9b729a059a0099048f678d488d0189107ee979956f2a6a9264595a294fe945a94112376732d22d9526db1bec18cc14d00f9504ac0012 0x462d80ed7c076b603b5301da782a97c114b608a570552982a93c154960aa470552180e8fc0747603a3701d1982657c112ae0994f04ca380e4fc0726e0992f04c9382a1380d8be0ac5b0462b81b14c074be03a5b01d2b80e94c0749e03a4b01d2181a57c132ae0994f044a380e4bc0724e03b5f01dad80ed4c094be04a5b0252b81294c0747e03a3b01d1b80e8cc132be0895701c9f80e4dc0925e0492703e2f81f15c0f8a603a5f01d2b80e94c0749e03a4b01d2181e57c0f2b60795703ca982a53c1129608947054a180e4bc072560392701c9182317c216bc03a5f01d2780e92c074861095f05cad84255c172a60a94f044a582251c152860392f01c9580e49c072460985f0842f02615c130a40984f0442380e0bc0704e0981f04c0b80f5bc07adc0ad6d01e376791b0076de03b6e01db680ed7c076bc03b5b01dac80ed4c156a403b5101d3780e9b81b4db9d26c01d3580e9a4074ce03a6501d3180e988094c39c2600552f82296c114ae0aa5301d1f80e8ec0746e03a3301cb780e5b80f2db9b16c01cb380e594072c40995f044ab80e4fc0726e0992f04c9380e1bb340d80bb7cc99ae012d302b49006a44025a601a8f02b4619704c01e3780f1b4158d60ac6a01e3382b198078ca03b6f01db700edb41569e0ab4e055a6e509bc154d60aa670ad3185693c0749603a470ad21e608fc1b47a15a3b0251ce588dc1b46a15a33025188265bc132ce0994f01ca38264fc0f27a0993703c9a8264bc1324f9346801e3200edb0096d003b64035b00128e00d46806a340ae3764d188096dc03b6a01db3012d880d69c06b4d0352681a9140d47a03a390351a80e8c40f27a07935026b78135b809ada15b6f055b582ad9f286c606b5f01dae836d6f246b20db5701daa81ad4c1b6a204a6b055350129a40d4ce0aa66025318129840d4ae0aa560552a81a8fc1b47c04a3b0351b8128cf064640996f04cb381a57c0f2ba0995703caa8264fc1326e0492f0349382ad7c116b608b57055a981297c094ae04a530251f8128ec0946e04a3303caf81e56c0f2ae0793f03c9d81e4dc0f2660492f0249381248c158de08c6b0463382b18c096de0ab6e025b6812d9c096ca04b63025b1012d3c0969604b47025a181299c154cc04a65025278569380949603a4a0252380e9180948604a420251f8128f80947a0996f044b382653c1328e0493f0249b8124bc0925a0492a024938124980f24b9012404635023198076dc04b6a025b300ed880d69c06b4d0553702a9880d49a06a450351e80e8e40d46a03a3103c9e81e4d4098be0fa5f07d2d83e95c1f4a60aa4f0452582291c154860695f034a781252c092860692f0249581a49c092460985f04c2b82613c1108e0982f04c1381207c0d02e04d6f026b70135b4156de03b6d035b582ada40d6ce03b65055b1e38d84156be08b5b045ab82ad4c0d4de0aa6e06d3681a97c154bc04a5b0252c81294c154a404a510351f8128ec0d46e04a3304cb781e5b40d2ce0796504caf82255c1327e099370249781a49c150dd8d06c05e3782b1ac158ce15c63025b7812db4096d604b6a025b382ad98096ca04b4f0ada7012d2c0968e04b43025a10129bc1b4dc04a6d025278569380949603a4a0252380e9180948604a420251f8128f80947a0996f04cb382653c1328e0493f0249b8124bc0925a0492703c9280f1bc2b8d603c670ae3182edbc2b6dc06b6b055b502ed9c156cc06b6306db1012d3c0969c04b4d035378369b8094d606a67025318569880749603a4a0252480e91c0748c04a430252080e8dc0746c03a3504cb782659c1329e039470349f81e4f41326e079350249781a49c07adc03d6d01db680ed94076ba03b5901daa80ed44094d204a610252e812964094aa04a5101d1f00e8c80f2ba0795501e3780f1ac078ce03c63025b7812dac096ce04b6301da780ed380969a03b4701da280ed0c0768403a6fc493700e9ac074d403a670553300e98c074c403a4701d2300e9140747e04a3e01d1e8265bc132ce0394f01ca38124fc0926e0392f01c9680e49c0f24a03c6d01e3280edb8076da03b4e01da500ed180768406a6d0353280e9380748406a3d0251c81a8d4094620793d03c9a81ed7c0f6b607b5703da980e97c074b603a5701d2980e8fc0746e03a33034af81256c0d2ae049530349f81a4dc092660392f01c9580e48c1f6be0fb5b07dab83ed4c074be03a5b01d2b80e94c0747e0695f024ad81a55c092a60693f01c9780e4ac072460985f04c2b8260fc1f07c0983704c1900e0bc0704e0481f0340b80f1bc078dc03c6b0563500f19c078cc03c63c3a3100edbc076d603b6701db180ed3c0769c03b4d035378129ac0d4ce04a6301d2780e9381b49a03a3f01d1f00e8ec0747203a3301d190128c4132de0996701ca780e5380f29b8614c01ca380e514072840393f01c9b8124bc0d24e0384ec28260135b809ada03b5d01daa8129a8114cc0da560252a81a8f80947a0492a024930135b809ada15b690adb080ed741b6b203b55035a88129a4094c204a5d01d2c812954074a20795d03caa80ed7c2b6b603b570ada981297c094b604a57025298128fc0747603a3703caf81e56c0f2ae0795303c9f80e4dc0f2660392f0249381248c078de15c6b01e3385718c096df8336e025b5812d9c096c604b62025a7812d340769603b4a01da380ed180968a04a6fc11370129ac094d404a670553301298c094c404a4f06d270129340747e03a3e01d1e8265bc132ce0994f01ca38124fc0926e0492f024968124a80924e0492603c92e04493426bf9f35bcc9abe54d4f224bf8f25bc612be2c94f1447f8823bc211be008cc132be0995704c9f8264dc1325e09927 16 65535 6 63 11 2047 21 2097151
def cc_39_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x81cd7827768669b46806680066085ca65c80589058805841564856015600558253c748ec47073a3438083704325331c2314231402fc623b116750ca709cb0027 0x1e37022da8076cc03b5901da481a9340949206a450252081e5340f28a0586e02c0b00f5f807afa03d7c02ebd00f5e40baf003d7601eba80f5d00bae403d71df2b800f5b811ad403d66056b100f178076fa03b7901dba80edc4116d403b6601da48369f4094f205a750253883e974074b203a550252881e5f40b2ea0795d01caa8161f80b0dc05816035b6012da0196c806b600251c01a8d009ade04d6e0563782319c0d8be06c5d0362b8331542b6de08b6b045b3ef0d8c0d6be03b5d035ad832d640d6ae03b55035a981ad441b6960db47025358229a80d4ce06a660253181695c0b4ac05a550252581a91c0d47e06a3e0251d81a8dc094660ca32094b782259c0d2be0695d034ab81e5541328e1293f0949b8124bc1925a069270349281611b728d003c6401db6056da02b6c806b6001e3e6e51c0176f805b7801dba056dc0096d80583402ebf03f5f42baf804d6e026b682b1f40b8ea0ac5d0562a80edf40b6f203b75dd1b8856db4116ca03b5ddc1ac80ed541f6a204a7902d3a8129c4114d404a6904533012984114ac08a5507d1f0328c80f2fa0597503cae81e5540b0fc0586e02c230160580d8dc03b4ddb1a480ed175e68208a6a045330129241f47c0ca3203ca681e5141325a0992502c37016058098a003c6cd8a306d0db00d6d006b64d79b06ccd500b0a805b44025aa0160d0078f9b1470d81be016de00b6e9af37002c1a0175f80dafa06d7c02ebd0175e40baf005d7602eba8175d00bae40fd71daab802b5b811ad408d66056b1013178076fa05b7901dbaec8dc4076ba0fb5901daaeb8d440d4fa04a7902d3a8129c4114d408a660252483e8f8194640797d02cba81e5740f2aa0992d04c928161f80b0dc0584402c0b02edb00d6d00ab64035b001a9b0094c005854d62be8175d4078fa05c7901e3a8571c40b6fc0bb7d05dbe016de80b6f205b7802dbb016dd40b6e805b72035b881adc02b6dc08b6a045b303ed881f6b415b56025a7012d340b4fc06a7d0353e0129e40b4ea05a72025388129c01f4dc0ca620652d03e9580749404a4901d230129040746c03a3503cbe8165d40f27a0793502c3f0161b80b0ac0581601e3602b1a0078c9a5460d322c04a5300b0a80584c01eb0016d40094a00795c01db7694d6b526ac03b4e01da500ed180768403a4e01d2101a8f40947205a350251881e4f40f26a0586e02c2b0160f80b02c0fb7c02c1e00ed500b079a657c06dbe016de00b6e9a537002c1e6a95f40baea03c7e01e3e80f1f00b8f403c7902e3c00f1d8078ea03c7402e3900f1c7508e003c6e0463500f19b4e8c5a445a01e2b00edf4076f203b7501db880ed380769a06a7d0253c8169d4094e203a4e0652680e8f80747203a320251881e5f40b2ea0394e03ca684a5300728a0394202c3f0161b80b0ac0384e02c260160580b8dfcf46d02e33817194158be08c5702db780edb40b6d605b6902db380ed940b6c7c9361e39af822d6c116afc6353df9a5ef4d1c0b4dfbb26d02d358129a40b4ce05a6502d318129876e4be08a5b0452b83294c19497ad247d591f8328ef4646e0ca3302cb781e5b40b2ce05965094af82255c1328e1293f0949b8324bc2524e0586e02c2f0161180b02c03d6fd02b700f5b4076d60ab6a01db480ed9c076cc03b6301db080ed5c076ac03b550ad3782a9ac154ce0ba6301d2f80e974074b604a5901d2b836954074a603a5101d1f80e8ec0746e03a3304cb782659c072be0395d01cab81e5540727e0393704c9782649c078da03c6601e3280edb8076da06a3d0251c81a8d4094620793d03c9a80f1bc158dc03c6d01e3380f194158c60ac6201db380ed98076ca0ab4fd01a702ad34154de08a6b0453382a98c2b49e03a4b01d2385690c1147e0aa3d0551d8128e41546e0da35045198128c4132de0896704ca780e51c1127e0793d04c9b81e4d41325e09927 16 65535 6 63 11 2047 21 2097151
def cc_39_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2f3a72f9bae9a068eed81b5804573b371c7653363086282614554f247763c2d3b823b4136d235c434c4287224ce1be413620f500ec20ec00e030e000a8e002a 0x21ade10d6701e378431b8078ce10c630863104316c218b403c570862b00ed9c076cc10b5b085ad042d5c216ac05b4f02da7016d34214de0ca6b0853383298c194b610a570ad2780e92c0748e0ca430851f81a8f41947604a390851b81a8d41946604a31084b784259c132ae1294f01ca38424fc0f27a1093703c9a8324bc2524e0585602c170435f8158f40ac7601e368171a8218d210c6802e3300f194078c805c6101e2a842df8116f408b76085b9016db80b6da05b6c02db5042da4216d005b66075b283ad900b6c405b6102db000ed540b4da04a6906d328129841f47a04a3907d1a8128c40b2da0796503c9e81e4d40b0ec0586602c270160f80b0780582e01ebf0235e807aec10d7201eb700f5b407ad805d6a01eb48435a007acc03d6501eb201758807ac205d6001e2f02ade8076ec03b6d02db500eda4216d003b6601db280ed90076c203b4902d368129a41b4ca04a6107d2e80e964074aa04a5102cb681e5940f2ba0395502c3b016198070bc0585c01c1f0160b8096f805b6c05db4042d90096c00583c026bf0135f409adc04d6d026b60171b4218ca0fc5d0862a856df4216ea03b6d085b480ed940b6c203b5ded9ac80ed541f6a208a7a0253c8229d8094e205a6a025348129a00b4cc06a6503532012984114ac08a5507d1f0328c80b2da0796503cae81e5540b0ec0586602c2b0161500b08c0583e024170135bc09ada06c6f0663681b19c0d8ca0dc5f06e2b81adbc076da06b6b035b481ad9c076ca06b63065b0842d7c216b610b57085a9836d2c1b68e05a6f02d370169b40d4be06a5e0252d81294c194a404a4b0652501a91c0d48c06a3f0251d81a8dc094660696f03cb681a59c0d2ca1095f084ab82651c2527e129370249781a49c0b0dc0586c02c230120b80b6d810b68085b2016d800b0780fd7e046bd0235d821ae405d6e02eb68175b00bad40fd69086b40175980daca06d6402eb10175840bac004c5e01db6842da4076ca05b6101dae83ed64076abd83510553d02a9d80b4da05a6a025348129a00b4cc06a6503532012984094920fa3e065190165b40f2ca0795d03caa8264b41324a0587602c330161780b0b80584402c1f0120b8176f806b7805dba01adc00f2f80585402c1a0175b7acaca03c6d0ae3480f1940b8c215b7e045bd022dd81f6e405b6e02db6816db00b6d406b69035b4016d98176ca0bb6402db1016d840b6c00fb5a0adab012d380969a0fa7e065390169b4094d206a65025308329681f4ac03a4a0252480e9180948203a3601d1a8165b40f2ca0793d03c9a8161d80b0cc0585602c270160d80b0680482e01e3e0431e0078e81ec7003cbe04a5300b0a80584c01db60160d00b6d810b6806db2016d800b07805d6dea2b280f1f8118f403c76e9a3900f1b8078da03c6c02e3500f1a4218d003c6601e3280f1900b8c403c6102e30749168078ac03b6d01db480ed94076c203b4e01da68169b4094d206a650253080e9381949a03a3e01d1c80e8c8094620596d03cb280e5380f29a1294c01ca280e5080b0ec0586602c2b00e1380b0980383e024170431bc218ce05c5f02e2e81715fc28abe036f085b5842d9fbe6c605b5f01dae816d6fbc6b205b5701daa816d4c0b6a3dd34bee1a3f689bc194d610a670653181697c0b4ba05a5b0252c81695fb24aa05a530252883292fae48fd523f0651df448dc194661296f084b381657c0b2ba0595703caa82651c2527e129370649784a49c0b0cc0585602c230160f80b05c08c6602e2b02adbc116d608b67055b182ad7c076ba0ab5b055ac82ad5c076aa0ab53e01a8f14d24154de08a6b0453382a98c154be06a5d0552d812964154ae06a55055298129475847e0ca3bd511b8328cc132de0896704caf81e574132ae0795504c9f8264dc1325e0992702c370161780b08805816e0a3202ad73826b003d6e046b502359807ac5c145e045b5022d980b6b3c33490352e8129640d4aa04a51d992281e5740f2aa0586e02c0b032d70096980ca4803522012d300d4780ca3002c2602b5bc11ace03c6f046358231a8078ce08c66e222d80f15c076de03b6ee71adf00d6b9a6afcc35602da7816d380b69bba26f0453582299c194c60ca5bd912b85693c0749603a4706521f2c8fc0d47a0ca3b0251cf288dc0d46a0ca330251884a5bc112ce09957094a780e51c2527e0793d0949b81e4d41925e1292702c370161580b02c08c6a01e3302ad68156ac03b4e0351e8128e40d46a04a3103c9e81e4d40b0dc0585602c0b0175f807afbc857c046b700f5b4158fa05c7501e2e82b154076f203b7501db8822da8076d203b6601db080ed58076aa15a7d0253c8169d4094e215a6d0453280e974094b20fa5501d2881e5f40b2ea0395d03caa8161f80b0dc0584602c0b02b5f40baea03c7d02e3c80f1d4078da08c6a0463300f1940b6fc15b7d0adbe00edb8076da0ab5a055ab022d381169bbc27d0253c8169d4094e20fa3d0251c83e8d4094620797d02cba81e4f40f26a0587e02c370161580b02c08c6a0463300f174158b40ac5601e2a822da8116cc03b5d02dad016d58076aa03b5402c370161780b02dc336402da670cd90156b805b4c04635023198156ddc1355055a702ad340d47a04a390351a8128c40f27a0793502c370160580bafdc557c056b700f1f40b8f203c75e22388231a8118cc03c5502dbf03adf41d6f805b7a02dbc816de00b6ec05b7502dba016dcb846e3c0370055b7022da8116cc0ab6201daa8369f4094f205a750253883e8f4094720fa350251881e5f40b2ea0793d03c9a8161f80b0dc05816 16 65535 6 63 11 2047 21 2097151
def cc_39_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa08d40068004d0c9a01320a6404bc3978126264c0494192811f1a3e047c08e851d023a047018e01190e32045448a811111faa2ffe427654c05358029 0x20237c022dd20125c7fc8f007934012490079247f55f003c7c01b1c1fc46001adf003b707d09f008a687e49800797c01e4901287c7e89b1f82547c89b1f826401e491f337c7e4dd1f72647d897004a4c0228f007934012490128247c8951f226c7b0931ea23c01e491e8028798091f004a7bc119ec2547a89500492403209009a5c7a0950079240160900995c7985500c93c01e051f426e7cc9b409a5d02696809a567c4955ee2547b4939eb24d0128f9e923d01e49804924026168098560160b5e702a7940980582501609009d6f02759c03c6f8391ba0c46b00f19e0b46382118809c5b02716803c5702715806b6f012dac06b67012d8c04b5b026d6806b57026d5806b4f01ad3403b4b00ed1c06b458189be0326e7f89ac08a6a7ec99c08a667d498de426202696c09a5a02695c09a5601a93c06a4e01a93403a3f00e8f80796e01e558039460124f8079260124901286f04a19c0985a02615c0985604a13c038470120fc0683704a0bc0582d04a09c0582501e05409d6f02759e3346f8bd1ae2c46788d18c09c5b02715c06b6f01edb807b6b884da806b6701ed9807b63840d8807b5b026d6806b5701ed5806b4f01ed3807b4b00ed2806b4700ed1807b4378cd0806a6f0129ac06a6701298c04a5b02696806a5702695806a4f01292c06a4701290c0796e01e558079460124f80492e04a1bc12867026168098570261581284f04a11c0783f0160f4068370160d40482f01a09c078150171b810c5e042dbc03b6d042dac10b69042d9c03b65042d8c1eb61042d7c0ab5b02ad5c10b530429bc06a6d0329ac04a6904299c06a6503298c04a6104297c0aa5b02a95c0ca537588fc0ca3b7508dc0ca330265bc1096e01e5b40796c02659c079650265880995f02655c0993f0264dc0992f02649c05866016158058440160f80582e0435f803d7d0175b803d6d0175b005c6d04319403c5d04315408b7a00ede403b7600edc405b6a00eda410b6800ed9803b6500ed9003b6100ed5803b550569f410a750169b404a6904299404a6100e97404a5903e95403a510165b40796500e574079550161d80586600e158058540161180383e0160b805d6d04359403c7d0231e808c7600f1d403c6d0171a810c690431a005c6600f19403c6400edf803b7d00edb803b6d00edb010b5a042d5808b4e022d3405a6d0129a410a650129840fa3d0128e40fa350128c40596d01e5940793d01e4d40587601619805856016138058360160d00582e 15 32767 6 63 11 2047 22 4194303
def cc_39_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc70f1c0c702cd4b206c80ae129c7a702942a502940a30a6c86ac5a4155514c24a24f8c3d04f4021708401920640190015404040c10300003 0x868961eb25000e9121d46e87118809c5a02715806b6e00eda803b6601ad8809b5a026d59ff34e7acd3406a3d0128e406a350128c40985a0261580583d0160d616244868d7003b548649f1ff23c01ad7004b507b497003a488549000795c04a17213254858931ec24c84c911eb35c854d521427c84899004a4c00e8f00492404a09009d6f02759e2046f0531ac14c6787d18c09c5b02715c06b6f01adb404b6b01ad9c06b65012d6c06b5701ad3c04b4b01ad1c04b4301a9bc06a6e01a9b409a5b02696809a5702695a1e24f86c93a1824b00e92a1724700e91a1124379090804a3f0128f81286f04a19c0985a02615c0985604a13c128470120fc0683704a0bc0582d04a09c0582501ad720d56e00f5b403c5d02715403b5d01ad5409b4a026d1808a6a02299803a5683c9540796e00e578079460124f8039260261280984601e05406b4401a9120d45c8149f008a7401a931ff24801a91007a4001e5100392400f5f004b4801ad120427c0229d006a4c02292006a4401e9000395401e5100392401ad1003c6e00f1b409c5a02715809b5a026d5806b4d828d2a0934601ad1406b4481c9b408a6a022999fc26501a93408a4a01e91806a4501a9100796e01e558079460124f8079260261680985601e0560747000f1b006c608089e1f32700229900796c01e491ff56e7cd5b409c6d02719409c5d02715605369810d8403b5d01ad6403b5501ad4406a5d00e96406a5500e9440585d0161540984a026119fa26401ad120025401249005824 14 16383 6 63 11 2047 22 4194303
def cc_39_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc600dcacedc136d81b14b524ce7e2925b38619bc0e1c830c838640030e2574269f36498c2166ccb8064032d0a1620ca812518528c013e109a0a2f3c11cb81ee0090c0009 0x4b4c00f5f414d7a02f5d803d7500f1f803c7d0271a809c6602f17814c5d012da809b66012d3404b4a012d2404b48900d1804b45062d1004b418f09f804a7a0229d804a720129a809a6602e97803a5a00e95804a528fc93804a4d06293004a4a01292404a488f891804a4506291004a4201290404a4001e578049360124980986a0261980584d0161140482d0160940bc748ed1a003c6400edb004b6800ed9004b600128e018a340628d00bc6e8ed18809c5a02715804b6e00eda803b66012d8809b5a026d580bb4e062d3404a4d01291404a3d0128e404a350128c40985a0261580583d0160d404d6f0135b804d6d0271bc09c6702717c09c5d02715c09c5502edbc14b6b02ed9e3c36302ed7c03b5d062d6e3a35902ed5c03b55062d4c18b51026d2c09b470129ac04a6901299c04a6301298404a5701295404a4b01291c04a3f0128ec04a370128cc0793e0124980c86f03219c0c85f0161740c8570161540984a02611c098460320fc0b8370120bc048270231a808c6600edb804b6a012d9803b62026d6809b56022d3808b4d01296809a560128f404a390128d404a31026168098560160f4058350135bc04d6e0135b408c6f0271b408c6702319408c5f02315c08b6f00edb408b6b022da408b6700ed9408b638e0d8408b5f022d6c08b57022d4c09b4b026d1c04a6f0129b404a5f01296c04a5901294c04a5101292c04a4a01291c09a460128fc04a3b0128dc04a330221bc0586d02219c0586502217c08857026128098470261180c83f02e0dc0482f01209c09d6f02759c03c6f02f1ac03c6702f18c09c5b00f15c0bb6f02edb80bb6b022da80bb67022d980bb63062d8809b5b026d6809b57026d5804b4f012d3804b4d0129bc04a6b01299c04a6301296c04a5a01295c09a5600e92c04a4900e91c04a4301290403a3700e8d40c86f03219c0985a02615c0985602e13c0384702e0fc0583d02e0dc058350120bc048270275bc09d6702f1be4146b02f19e3d46302716c09c57012dbc04b6b012d9c04b63012d6c04b5a012d5c09b56012d3c04b4b012d1c04b430129be3926e0129ac04a6a01299e3726601298c04a6201296c04a5a01295c09a5601293e3624e01292c03a4a01291c03a4601290c04a4201e538049360124980c86f03219c0985a02615c0985603213c0b8470120fc048370120bc0482d01209c05825026d6809b5601e9b806a6a01a999ff26202696809a5600e93803a4a00e91803a4200e8f80796e01e558039460124f80392600e4900985a0261580582d016094078158c59f803e7d00f5b409d650531e803c7900f1d803c7100f19803c6501edf808b7a01edda2037200edb803b6d00edb003b6a01eda63436800ed9806b6501ad9003b6200ed8403b60026d6807b5600ed3803b4a00ed2403b4800ed1803b4201ed060e34000e9b404a6901a99403a6102696809a5601e5f80396e00e5b00795600e5180493e0124b80386d0161940985a0261580583d0160d40781500ed620d35001ad323234801ad11ff34001292006a4401e51014c6e05318809c5a02715806a6e00e9a803a6601a98809a5a02695807a4e00e92803a467fc90804a3e026168098560160b4058250535f803d7d00f5d414d720275a809d6600f1d803c750271a809c668c517814c5d01edf808b7a01edd814b72026da807b6601ed7803b5a00ed5a0c35201ed3806b4d01ad3014b4a01ed263034801ed1806b4501ad1008b4201ed0408b400269a809a6601a93404a4901a91404a4101e5f80796600e5580794601e5100493e0124b80986a0261980584d0161140583d0160d40781501edb808b6a01ed9814b6201ed780ab5a01ed581fb5200ed3803b4a00ed1803b4207e9780ba5201e5b80795e00e5180493e0124b81f85e0561480583d0160d40781500f1b814c6202716803c56026d6809b5601a9b808a6a01e99806a6202696809a5600e93803a4a00e91803a4200e8f80796e01e558039460124f80492e026168098560160b40582501e05403e7e0539f403d7e0275f62e57c00f5d403d7200f1f803c7d00f1b803c6905318803c6102716803c5600edf806b7d01adf003b7a00ede403b7800edd803b7500edd003b7201edc62d37001edb808b6a01ed9814b62026d6807b5600ed3803b4a00ed1803b4200e9f806a7d01a9f003a7900e9d403a720129c404a7002696809a5600e5f80797c01e5b80795600e5180493e0124b80387e0161f41287c00e1d403872026168098560160f40583501e05403a5802294006a44026d6809b5600e9b806a6a01a99803a6202696809a5601e93803a4a00e91808a420128f80796e01e5580985a0261580582d016094078157a88e22623401e4d1e9348894d120427c8a49921c25c01a9300794401249005824828d4007b4c7a4d0006a4401e5122625405a8f00492401609004b4c82494006a3c8948c00793400f5f414d7a0535d803d7500f1f803c7d0271a809c6605317814c5d01edf808b7a01edda1f372026da807b6601ed7803b5a01ed6403b5800ed5a0b35201ed460835001ed3806b4d01ad322b34a01ed262a34801ed1806b4501ad122834201ed05e43400269a809a6601a9362724a01292404a4889091806a4501a91004a4101e5f80796600e5580794601e5100493e0124b80986a0261980584d0161140583d0160d4078150231a808c6600edb806b6a01ad9803b62026d6809b56022d3808b4d02696809a5601a8f404a3901a8d404a3101e5b807956026168098560160f40583501e05408d6f02359c08c6f0231ac08c6702318c09c5b02715c06b6f01adb406b6701ad9404b63012d6c09b5a01ad5c09b5601ad3c04b4b01ad1c04b4301a99c06a6601a99408a5b02296808a5702695808a4f88893808a4b00e92808a4700e91808a4302290804a3f0128f80796e01e558079260124900886f02219c0985a02615c0985604213c108470120fc068370220bc0582d02209c0582501e05403a6c7fc9a006a6400e9821d24c00e91004b4801ad121c25c00e95006a4c00e92003a4401e90007944 17 131071 7 127 11 2047 22 4194303
def cc_39_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x809b3ed5df584ee33703bb51c192d8bd3157db2bc095a8ea0744fe1248dd238285723b5d9a1e4b8625b042d02135cc978c47911d798d65452641bf5073b008c402860005 0x275f407d7500f1f407c7900f1d66047101edf80bb7d02edf007b7a01ade406b7801edd807b7501edd007b7201adc406b7097cdb808b6a022d9818b62026d6809b56012d3804b4d01e9f806a7d01a9f004a7901a9d407a720129c404a700629b816a6202696809a5600e92804a4900e91804a4100e8d803a3501e5f80796e01e5580587d0161d40985a0261580583d0160d40781500edb809b5a026d5803b4e00ed2803b4600ed0803a4e00e92403a4201290406a3d0128e406a350128c40796e01e5580793e026168098560160f40583501e05418b7c01e4f009d7d01f5d403c7e00f1f403c7c01f1e803c7901f1e003c7600f1d403c7401f1c803c719751c003c6e0231a803c6697118809c5a00f15803b7d00ede403b7500edc403b4e00ed3406a7d0129e406a750129c403a4e05a93403a3e00e8e403a320128c40797e01e5b80795600e5380794c0161f4058750261680985600e1380584d04a1300384500e1080781501f1bc09c6d01f19c07c6502717c08c5701edbc03b6d01edac07b6901ed9c03b6501ed8e6e3619b0d7c08b5b022d5e6b353026d2c09b4701e9be6826d01e9ac04a6901e99c07a6501e98c04a6198497c08a5b02295c16a5302692c09a479788fc16a3b96c8dc16a3301e5b80795e01e5180786f0161b4078670161941085f02215c0984a02611c0984604a0fc1283704a0bc1282701e05403d7e00f5f403d750535c809d6a00f59814c7e01f1f41ac7c0231d807c750231d007c7201f1a809c6600edd803b75026da809b6600ed7814b5d01ed3807b4d01ed325025d00e95407a4d0129241aa4501290414a3d0128e418a350128c40797e01e5980395600e5180793601e4d00792e0261a809866016134058450160f40583501e05403d7d0535e803d7600f5d41ac7e01f1f41ac7c01f1e808c7601f1d41ac7401f1a809c6600edf803b7d026da809b6600ed7814b5d01ed3807b4d01ed3007a4d0129241aa4501290418a3d0128e418a350128c40797e01e5980395600e5180793601e4d00792e0261a809866016134058450160f40583501e05407d6f01f5b807d6d0271bc09c6702717c09c5d02715c09c55052dac1ab6900ed9c1ab6306ad8403b5700ed5409b4b00ed1e5426f0529ac14a6705a98c1aa5f01a97416a5b0129641aa5701a95416a5301294409a4b02691c1aa3f00e8ec03a3705a8cc1286f04a19c1285f016174128570161540984a02611c0984604a0fc0383704a0bc1282701f5bc07d6e01f5b408c6f0271b408c6702319408c5f02315c03b6f00edb403b5f022d6c08b59022d4c1ab51026d2c03b470229bc06a6d0229ac04a6902299c06a6502298c04a6102297c08a5b02295c08a5302692c09a4706a8fc03a3b00e8dc16a3301e5b80396c01e578079460221bc0586d02219c0586502217c08857026128098470261181083f00e0dc1082f04209c0781501ad300793401b5b004d6801359006d6001296006a5401e59004e7e0139f409d6d02759403c6d9551a403c650631865437e01ede808b7601edc806b6e01edb406b6c01eda807b6901eda018b6601ed941ab6401ad8807b6101ad8007b5a026d5814a7a0129e414a760129c414a6605299418a4e05a90806a3d0128e406a350128c40797e01e5980796401e5580394600e4d80492e0161b405865026168098560160f40583501e05406b4c01e4d004e7e0139f409d7d0275d403c7d0531e403c759491c414b7e01edf41ab7c01ade807b7901ade006b7601edd406b7401edc807b7101edc014b6e01eda808b6601ed8807b5a026d5814a7e05a9f414a6e0129a414a6201298409a5a02695806a3d0128e406a350128c40797e01e5f00796e01e5580394600e4d80492e0521f80587d04a1f0058750521c80985a0261580583d0160d407815012d125057a00f5d81ac7e01f1e81ac7601f1c807c6a0271980bb7e052de80bb76062dc809b6a026d9803b5e012d7404b4e012d3404b4c0629f80ba720269a809a6600e96803a5900e95804a5101e92804a4901292007a4601a91406a4401290403a3600e8d40797e01e5980395600e5180793601e4d00492e0261a809866016134058450160f40583501e05409d6f02759c06c6f01b1b806c6b0231a806c6701b19806c6305b18806c5b02716806c5701b15803b6f06adac03b6706ad8c09b5b00ed5c03b4f00ed3406a6f0129ac06a6701298c04a5b01a95c06a4f01a93806a4d01a8fc06a3e00e8ec04a3305a8c80796e01e5580694e00e530039360124b80f86f03e19c0985a02615c0985601a13c0684e0161340584c01a11c0584501a1080f83f00e0dc0482f01a09c078150275bc09d6700f1be5946b00f19e5846302716c03c5701edbe5736e01edac07b6a01ed9e5636601ed8c07b6201ed6c07b5a01ed5c09b5694c9bc16a6b94499c16a6302696c09a5793c93c03a4b00e91c16a4301e8fc07a3d01e8ec04a3901e8de4e23501e8cc04a3101e5b80795600e5180393601e4b81286f04a19c0985a02615c0985604a13c0384701e0fc0583d01e0dc0583504a0bc1282701e05408d6f02359c03c6f00f1b403c6700f19403c6300f16c03c5700ed9c03b6600ed9408b5b022d6808b57026d5803b4f00ed3808a6f0229ac08a6702298c09a5b02695c03a4f00e92c03a4700e90c08a3f01a8f408a3b0128e408a3701a8d408a330128c40886f02219c0985a02615c0985600e13c038470220fc0583d0220dc0583502e0bc1082702edf004b4c02e92006a44012d3006a3c02e8c01284c0275bc09d6700f1bc03c6d00f1ac03c6700f19403c5b00f15c03b6f00edb803b6d026d6c09b5a026d5c09b5600ed3c03b4e9209bc0ba6b05299c0ba6302696c09a5700e93c03a4b00e91c03a4392c8fc06a3d02e8ec04a399288dc06a3502e8cc04a3100e5380792604a1bc12867026168098570261580384f00e11c1283f0160f4128370160d40b82f04a09c03b6c012da003b6400ed8004a3801a8d003b6e00eda803b66012d8809b5a026d5803b4e01a8f403a3900e8d403a3100e53806926026168098560160f4058350139f804e7d0275b409d6500f1f808c7a00f1da4847200f1b803c6d00f1b018c6a00f1a64746800f19803c6500f19006c6200f18406c6002716803c5600edb403b6900ed9403b6102e9e804a790529d804a710529980ba6500e93806a4d01a93003a4900e91403a4201290404a4000e8f803a3200e5380393e01a4980586d0161940985a0261580584d00e11403b6e012da803b6600ed8809b5a026d5803b4e0529b80ba6202696809a5601a8f403a3900e8d403a3100e53806926026168098560160f4058350139f804e7d0275f409d7500f1f803c7d00f1f006c7a00f1e406c7800f1d803c7500f1d014c7200f1c64547000f1b808c6a00f19814c6202716803c5600edf403b7900edd403b710529f80ba7d0529b804a6902e98804a6102696809a5601a93403a4900e91404a4100e5380393e01a4981487e0161f41287c0161d41487202616809856016134038450275bc09d6700f1bc03c6b00f19c03c6300f16c03c5701adbc0bb6e01adac06b6a01ad9c08b6601ad8c06b6201ad6c06b5a01ad5c09b5600ed3c03b4e01a9bc06a6e0129ac06a6701298c0ba6201296c09a5a01a95c06a5600e92c03a4a00e91c03a4600e90c03a3700e8d803a3503e1bc0f867026168098570261580384f00e11c0683f0160f4068370160d40482f01a09c09d6f02759c03c6f00f1b803c6b9311a803c6700f19803c6392518803c5b02716803c5700f15803b6f00edac03b6700ed8c03b5b00ed5e4626f02e9ae4426702e98c09a5b02695c03a4f90c93403a4b00e92403a4700e91403a4301290403a3f00e8ec03a3700e8cc0394e00e4f80792604a1bc12867026168098570261580384f0161340384700e1140383f00e0dc0b82f04a09c0bd7e00f5f403d750535c809d6a02759803c7600f1d409c6a0271980bc5e05317404b6a026d9804b4d012d2404b45012d0414a7e0129e808a760129c804a6a0269980ba5e00e96803a5601294808a4e01293408a4c01292804a4901292014a4601291418a4401290804a410129000795e0124d8049260261a809866016134058450120b405825012d3018a3c0128c00bb7c8ecd7004b4c01292018a44 17 131071 6 63 11 2047 22 4194303
def cc_39_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc315d8b1e995937aa8f19c6e160b58eab673c339a099968cb825919a5add290890883adb1b640b54c48a422c310a184f6c27800f4906c1c36001a810b8381098010e0001 0x29c45fa5515c03b5fa4cd6c03b57a34d4e8734b00ed1c04a5f01296c04a5701294c04a4b01292804a479fc91804a3f00e8ec03a370128cc0795f01e56c0795701e54c0794b01e51c0793f00e4dc0793300e4bc0492701248c0c85f03215d8104a03211c810460320fc038370120bc0482701e07c07817ce55bf2556700f1bf2046b00f19f18463c4916c03c57012dbf0536e012dac04b67012d8c04b62012d6c04b5a012d5ef5356012d3c04b4d00ed2c03b4a00ed1c03b46012d1404a6fb3c9b804a6b0129a804a67b3099804a6301298804a5b01296804a57a7c95804a4fa7893804a4d00e8fc03a3e00e8f41696f05a59c0995705a53c039470124fc049370124bc0492d0124a804927012498079259f84900c86f03219d8005a03215c8005603213c038470120fc048370120bc0482d01209c0582503205c14d7e00f5f407d6e00f5b407d6c0271f409c7501f1b409c6500f17409c55022de803b7900edd803b7101eda803b69052da003b6600ed9403b6400ed8403b5600ed5407a6d0129a414a6501298403a5d01296418a5500e9440797601e5980395601e5500393e01e4980586d0161940385d0161540984a02611807d6d02759403c7d0231e808c7600f1d403c6d01f1a814c690531a007c6600f19403c6400edf803b7d00edb803b6d00edb009b5a026d5808b4e022d3407a6d0129a414a6501298418a3d0128e418a350128c40797601e5980794e01e4d80793401e4980586d0161940985a0261580583d0160d409d6f02759c03c6f0531b803c6705318c14c6202716c09c5a00f15c09c5600ed9c03b66026d6c09b5a026d5c09b5601ed3c07b4e01ed3414a6f0529ac14a6705298c09a5b02695e7624f00e92c03a4705a90c14a3f01a8f414a3b0128e414a3701a8d414a330128c41286f04a19c0985a02615c0985604a13c0384704a0fc0583d04a0dc0583504a0bc1282701edb00bb68052d9004b6001e4f004d7e0135f404d6e0135b404d6c01f1b409c6502717409c5500edb414b6900ed9407b6100ed767935900ed5418b510229e804a790229d804a7101e9a804a690129a007a6601a99406a6401298408a5602295418a3e05a8c80797601e5980795601e5500793e01a4980586d0161940585d0161540984a02611804d6f0135b406c6f0271b406c6701b19409c5f02715c06b6f00edb406b6b01ada406b6700ed9406b6305ad8414b5f052d6c14b57052d4c09b4b026d1c06a6f01a9b806a6d01a97c06a5e01296c04a5305294804a4b02692806a4701a91806a3f0128ec06a370128cc0686f01a1b80586d0161b0068670161940686203e17c0f857026128098470261180f83f03e0dc0482f01a09c06b4c012d2004b4401ad0004a3801a8d006d6c01e55007d6d02759403c6d9d91a403c6501f1867537e022de808b76062dc807b6e01edb407b6c01eda806b6901ada007b6602ed940bb6401ed8806b6101ad8009b5a026d5804b4e012d3418a7e05a9c806a6d0129a406a6501298409a5a02695803a4a01292403a4601290403a3600e8d40797601e5980794e01a4f80793c01a4980586d0161940985a0261580583d0160d403b6c01e4d007d6d02759403c7e0231e803c769cd1c803c6e00f1b403c6c01f1a803c690531a003c6600f19403c6401f18803c6101f18009c5a00f15803b6d00eda403b6500ed8403b4e00ed3406a6d0129a406a6501298403a4e05a93403a3e00e8e403a320128c40797601e5980394e01e5300393e01a4980586d0161940985a0261580384e0161341284c00e114038420271bc09c6701f17c07c5d01f15c09c559f0dbc14b6b052d9e7b36301ed7c03b5d01ed6e7a35901ed5c03b5501ed4c07b51026d2c09b479e09bc14a6b05299c16a6301e97c07a5d01e96c04a5901e95e7725501e94c04a5102692c09a479d08fc16a3b9c88dc16a3301e5980795601e4f80792604a1bc1286701e17c0585d01e15c05855026128098470261181283f04a0dc1282f04a09c16b5c012d3016a4801a91003c5801f14004b4c05a94006a3c05a8c00794c04a13009d6f02359c03c6f0231ac08c6a00f19c08c6602716c03c5700edbc03b6e026d6c09b5a026d5c09b5601ed3c07b4e01ed366526f0229ac08a6705a98c09a5b02695e6024f00e92c16a4900e91c16a4305a9067023f01a8f416a3b0128e66f23701a8d416a330128c40796e01e5581086f02219c0985a02615c0985604a13c0384704a0fc0583d04a0dc0583504a0bc1282701e05408c6a00f19809b5a026d5803b4e01a8f404a3901a8d404a3101e5b807956026168098560160f40583501e05407d7e00f5f66d57c0235b803d6d0271f407c750271b408c6500f17409c5500ede403b7500edc408b6a00eda403b6600ed8403b5600ed566a27d0129e407a750129c403a5d01296418a5500e9440797e01e5b8079460161f40587500e174058550261280984601e05409d7d01f5d403c7d01f1e403c7500f1b408c6a02319803c6501edf81ab7d06adf003b6e00edb409b5a026d5808b4e022d366927d0129e407a750129c418a3d0128e418a350128c40797e01e5b8079560161f405875026168098560160f40583501e05406d6c00f5a016d6400f58004a5801a95006b6c012da016b6401ad8004a3801a8d004d6f0135b809c6f02319c06c5f01b17406c570271566a36f022dac08b679a4d8c06b5f00ed7406b5b05ad6406b5700ed5406b5301ad4409b4b026d1c04a6b0229a806a6701a99804a6301a95c06a5601a95404a4b01a91c06a3f01a8f804a3b01a8dc04a3305a8c80796e01e5180f86f02219c0685f016174068570161540984a02611c0984603e0fc0f8370120bc0682701e05408b6a022d9818b4e05ad0809a5a02695a6724e00e92803a4698c90804a3e01e5b807956026168098560160b40582501e0566446800f19003b6c98cda01ab6401ad8016a4001249003c7c9911c00bb7c01ede003b7498cdc00793401f5f818d7d9995f004d6e0135b409c7d01f1d409c5d02715403b7d01ede403b75994dc403b5d988d6403b55062d4404a7901a9d404a710229a804a6902299804a6102295808a550628f816a3201e5f80796e01e5180587d0161d40585d0161540984a0261180781501317006b4c012d2004b4401ad0004a3801a8d018d7c 17 131071 7 127 11 2047 22 4194303
def cc_39_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xba897402a095381a505460a8c05180a0071852300381c6c08d605a41348060128675080a10042008008f8115932a0252049819281240248008020020 0x375bc0dd6700f1bc03c6b00f19c03c6300f16c03c5701adbc0bb6e01adac06b6a01ad9c08b6601ad8c06b6201ad6c06b5a01ad5c0bb5600ed3c03b4e012d3404a6f01a9b804a6b01299c04a6301298804a5b01296804a5701a95803a4b00e92803a4900e91c03a4600e90c04a4100e8dc03a3600e8d41696f05a59c0995700e53c0394701a4fc0693d01a4dc079350124bc049270321bc0c8670361680c8570361580384f00e11c0683f0160f4068370160d40482f01209c0c817a6d19a9b45600ed769d35900ed5688351a30d2404a5d01296404a550129440795d01e5640795501e5440794901617405855a6058004a3801a8d29846c01e5b29845ea5c06821816a6d1ba9b45e00edb68936900ed969a3610129b404a6901299404a6101e5b80796d01e5b00796901e5969916201e586961600161b40586500f1b803c6d00f19691462a2d16803c5600ed9803b65a24d6a9435600ed3a9134d01296a8325601293403a450128f404a390128d404a3101a4f40793901e4d4079310561688b0560160f40583501296006a54a049108a044a3c8d28f24c0128f28f35a00ed580da4a01a918069310361280d84601a0b80682200f1b69146a00f19803c6500edb803b6da20d6a9235600ed3a9134d01296a802560128f404a3a0128e404a38a408d804a35a388d004a3101e5040693d01e4e40793501e4c41585a2241580583d0160d403b54a284e0079340128e006a34a315ba8b46a00f19803c5503adba8936a03ad9a8836200ed5404a3d0128e404a3501e5040693d01e4e40793501e4c40583d0160d48804421c0d28523800e8d08604421411084044a0897006a54a049108304401b17e8645b01b15e84453012d3803a5fa0c96c03a57a0094c03a4f01a92c03a4701e57c0795b01e55c0795301e53c0694701e50c0692f00e49c0792303217c0c85703213c068470320d4820340320bc0382701e07c07817 15 32767 7 127 11 2047 22 4194303
def cc_39_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x92024808f0e3c08f0228586121808115b546c05b006c01ac16b01ac06b01ac06b01a8155554834b1d2034704fc83e04f803e00f41322c032 0x13152ba144adc11004b54ae88e0049380820e0128340131500994808251005844012d52b72380124e00983804a0d2b1566af91babd46d01315404c54a8cd66bc34aaecd2404a4a0129240794d02652ab914601e51407944016136b804aad81180584501611004c6cac91b004b60ad11b804c6901318804c61013182b445eacd166b1452ac1146af36ea84da6ae362ab4d86ac26e0129a404a62012986ab16e0265880586d01619404c5401e51005844a89162a936c01ada00db64022d82a135823815004b5401e4d0058340131400ab6c01ada00ab64a9cd82a63540128e00da3423415003b54012d72a456ea8d58aa246a00f19aa136a03ad9804a3a0128e40ea360160f405835b295bec856eb155ac08d6ab0d59c08d66afd58eb5562aa919804c5e00edbea836b00ed9ea5363036d6c06b59a80d2404a6f0129ac04a6701298c03a5b00e96404a490128fc03a3b00e8dc0996f02659c0995f01e5740995701e5540993f00e4dc0492f01249c0c86f03219c0c85f0161740c8570161540c8452301100c83f00e0dc0482f01209c09817 14 16383 6 63 11 2047 22 4194303
def cc_39_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xa289a201a200a2009912990096069581899889018704870087008700820a5d4a501a46141c541c0019851980111110810f030c060b81060b060005810501000a 0xb711e003c74b5d1a003c6400edb004b6800ed8004a38b548d09704400f1b6d946a00f19803c6500edb404b6ab44d6add35600ed3adc34d0128e804a39b6c8d804a31056168960560160f405835b651c003c6c01b18003b78012dc003b6401a8d003c6eb5d1880dc5a00f15803b6e00eda803b66012d880db5a036d5803b4e01ad3404a4d00e91404a3d00e8e403a3500e8c40793d01e4d40d85a0361580583d0160d406b5801b1a00bb7c00edb2d5234b4d5f2a456c0371a003c64b48de2d137002adb00db6802ad9006b600135bc04d6e0135b6f446fbc91b6f0467ba9196e745fb21176e5457b8915403b6fb84daedf36900ed9ede363b68d8403b5f00ed76d835bb58d6403b5700ed56d435301ad46d034b00ed1c04a6f0129ac04a6901299c04a6301298404a5f01297404a5b00e96404a5701295403a5300e94404a4b01291c04a3f00e8ec03a370128cc1696f05a59c1695f01e5741695701e5540994705a4fc039370124bc049270321bc0c86d03219c0c86503217c0585d03215c058556081280c8472541180c83f00e0dc0482f01209c0c8170231a803c6600edb804b6a00ed9803b6202ad680ab5600ed3806b4d01a9b804a6201296806a5601293403a450128f403a3900e8d403a3101e4f40793502a1680a8560160f40583500f1b403c65022db80bb6d02ad680ab5600ed3808b4d0229b803a620129680aa560128e404a310221b80886202a1680a8560160f4058350135bc04d6e0135b408c6f02b1b408c6702319408c5f02b17408c5702315403b6f00edb408b6b01ada403b6700ed9408b63b38d8403b5f022d6c08b5900ed5c08b53b34d440ab4b00ed1c04a6f0229b804a6d00e9ac03a6901299c04a6501298c04a6200e98403a6001297c08a5e01296c04a5901295c04a5301294804a5101292c04a4a01291c0aa460128fc03a3b00e8dc04a330225bc0796d02259c0796502257c0895702651c1493f00e4dc0492f01249c0886f0221b80586d0161b0088670161940886202217c0c85d02215c0885502a1280a84702a1180c83f00e0dc0482f01209c0c817b1d5e2bd570023592cb464250112c656eaf55b6b4466b2515803b5d01ad6403b5501ad46a434901297403a5901295403a5101e5740795501617405855b0919004c5401e51005844b1d9f008e74acd5d2c646c01316093054016172be57c0235a2c1560b111f003b7c036dc00da7c00e9c01697c0321f092044b091b090044af59f2c1674ac15d008c6c013152c03480129201694423c1500c844 16 65535 7 127 11 2047 22 4194303
def cc_39_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3027569b0a6c092264028e0a30282293b44b0d2c04128fc23b10ec03908e403900e402d30ac22a049c327008c423008c011483830e0000e 0x6c6e01b1b6fc369be4d8403b4dbfcd2afe34600ed1403b440129b404a6a02299804a6501293404a4a02a91804a4502a91006a3e0128f40492a01249803c5402a952fc67000f192fb36c01ad9008a7401a8f004a30a0c4909c05400ed500aa54a084909b05402a99281124be59c003c6cbe0db006b64bdcd500aa740128e006a34a004909a05401b5bf0456ec095ac06d67c0158efd56201317803b6fbe8dac03b67bd8d8c03b5f00ed7406b5b00ed5c03b550129bc04a6b0129a804a6702a99804a6301297c0ea5e01297404a3f01a8f804a3d0265bc0996702657c069570264fc039370124bc0492d0124a804927012498079259fc4900c86f03219c0c85f01a15c0c8452641100c83f00e0dc0482f01209c098170135a2ed474b9119004d6ab9919aed456bccd66d1351b4cd2404a590129440585d01615404c54016112f157cbb51b2b445c05a5f004c54016112ef56ebb95b6ed46eba117ad2369bb0d8404a69012986eb16e0265880586d01619404c5401611004c6cba55f2e8474b2519004e78b991b2c945c05a5f004d69b251bae445e00edb40db6900ed940db610129b404a6901299404a61b8c5b80796d01e5b0079650265880586d016196dc47000f1b00bb6400f1b403c6502ed980bb65b48d6ae035600ed3adc34d0128e404a31056168980560160f405835 14 16383 6 63 11 2047 22 4194303
def cc_39_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xad06aa06a9029a9d9805960475c1728670056f81698c65094e2e4b854b804b804905488140903d863a863805368336802d9210ba0a0d09020606050200890001 0xc70d12dc27c0229d2d725402291291124c70d7004b4cb6c9f006a3c0128c29012401a9128f124c711a803c6600edb803b62036d6806b5601ad3403b4a00ed1803b45b549b804a620129680da5600e93804a4d01a8f804a3d0124b40492a01249807925a384900d85a0361580683e01a0c80482d0160940bb7cb5cd7004b4c01292006a4400f1f003c74022d7004b4c00f5f71e57a00f5d803d7500f1f803c7dc4d1ab1f46600f17b1e45dc28df804b72012daaf6366012d7403b5a00ed5803b55012d3404b4a012d2404b48c74d1804b45c6cd1004b41b789f804a7db689f004a7a0229d804a75b349d004a720129aaa526600e97804a5dc6893804a4d01a93004a4a01292404a48c6491804a45b3891004a4201290404a4000e8f803a3d01e534079450124b40492a01249807925a344901586a2841980584d0161140482d01609403c64b4c9f00aa74a909b00aa64a304900eb540229d2a22640369128b12401a9131545c012d2006b44b489f008a74a8499006a4c01292006a4401290007944a2449004b4801ad12d127c02a9d006a4c01292006a4401290288124c5d9fb1657a00f5d803d6503b1fb1447a03b1db1347200f1970837e012dc804b5d00ed6803b5600ed5404b4d012d2804b49012d200eb46012d140eb44b409f804a7a02a9d804a72012996a026400e97804a5d03693804a4d01a93003a3e00e8f40794d01e5140492d0124a80492601e49687124016134058450120b4058250135a30d4640229d004a5802a9531057c00edf30f3700229901697c02295004d6901b1bb0d45e036db803b6d00edb003b65036d8804a6501296808a5601291406a3e0128f40492a01249803c7c00f1b00bb640229d006a3c0128c003c6400edb003b640229d004a3801a8d003c6c00ed930726401a93006a3c00f19006b6c03ad9004d6a01359804c6e0131b404c5e00f17406b4d036d1406a5901a9470724901a9040694d05a5140684d0321140d83a0360d804d6f0135b804d6dc451bf0e46701b17f0445d03715f0c45500edbf0b36b00ed9f0a36300ed7c03b5dc24d6c03b5700ed5406b53c20d2c03b470129bc04a6b0129a804a6702299804a6301295f0625601295404a4b01291c04a3f01a8f804a3d05a5bc1696701a57c1695702651c1693f00e4dc0492f0124a8049270124980c86f03219c0685f03215d8304a03211ca00460320fc038370120bc0482703205f0356e01b5b406c5600ed7403b550129a808a6601a95804a5501a8f804a3d0124a80492600ed100aa44c0d1b008a7402293004a40a184909f054a144909e04401b9f006e74c04d2003b4402a9d004a4802a9128412427415003b44 16 65535 7 127 11 2047 22 4194303
def cc_39_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb78ab701b406b400b204963893068e89890b830c8281828078157800778173096c8d6a056a0062106181608260015f81590d3940348932052a1028040644000c 0x3b54012d2006b44bcc9f00aa7401a93004a4801a91004a40a744900aa44cf55f004d6cc351500aa740129a00aa64ced5f004d6cad1192e4454ce15db3856600f1b73e46900f19713461c5d1671137e012dcb3c36e012db70436c012da404b65012d8804b61012d8004b4d00ed2803b46012d16f427e0129f6f227c0129e808a760129d40aa740129cb3a26e0129b6c826c0129a804a690129a00aa660129940aa6401298804a610129800da4e01293403a3e00e8f40796d01e5940492d0124a80492601e4969c1240161b4058650120b405825cd11c2ed26c022992b425c02a9529b124c559f33137c012dc004a780229d008a54abc9132a17c0265c33457c00f1f33037c012dc004a780229d008a64ab895008a44ca45f00997000ed6003b54012d2006b44bb09f008a74ab499006a4c01292006a440129029a12402a9533456ec3cdb804b62012d3404b4acccd1804b450129b404a6a02299804a6501295404a4d01292808a4601291406a4400e8f803a3d0124a80492601a8d004e7ccc4df3303700129e008a74022952ac244ca05f0099700135a406b6e00edb403b6501ad8806a6601299404a5a02295806a3e0128f40492a01249804e7cad11b32717c0265c00796c0135a403b6d01ada403b6501ad8404a6d00e9a404a6500e9872c16e01e5b40796c01e594099620161b405865052590149640224d0149640135832a37cca4dc32827c0129c32717c0125e0089740125c00796c052592eb15c022552ab144ce15fb3856ecdd1f803c7d00f1f31447900f1d736472cd51c732470cbcdf804b7dcb8df004b79012dd404b72012dc404b70c38db804b62012d3403b4a00ed1804b45cb49f804a7dcac9f004a7a0129e404a780229d804a750229d004a720129c404a70bc09b804a6dba89b004a6a02299804a6502299004a62012956aa25403693804a4d00e8f803a3dc985f80797d05a5f0079750265c80492d0124a80492601e496951240161f4058750120b405825012da006b64b809f008a7402a9b004a6803699004a60a5049003c54012d3008a7401a8f004a3000edb804b62036d6806b5600ed2803b460129a808a6600e93804a4d01a8f804a3d0124a8049260361680d85600f1f003c74b5cd7004b4c00f5f803d7d00f5d71e572c595a803d6600f1d803c75c511ab2446600f17b1e45dc2cdf804b72012daafa366012d7403b5a00ed5803b5500ed5004b4d012d2804b49012d2323346012d1722344012d06e127e0129f6df27c0129e808a760129d408a740129c804a6aaa099803a5e01297408a4e01293406a4c01292804a4901292321246012916d624401290804a4101290003a3e00e8f40794d01e5140492d0124a80492601e496931240561a8a3066016134058450120b405825012da006b64bdcd52dd27c02a9d00da6c0129a00aa64012982a6254a48490a2054 16 65535 7 127 11 2047 22 4194303
def cc_39_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9643c80660d66e3c6714138a01c304e082704037c0dbe00de81698bb4809a302d0826800ab1214722a3804d88a02d4f0227800370a166a4a222510023c98de8046520046 0xedf008b7800edd35f370052da007b600860f003b6e01eda803b69052da003b6601ed8803b6101ed8003b5e022d6803b56d64d4803a3e00e8f40393e0364f40392e00e4a4039220124840383e0160f41283c00e0d403832d915fb6456e00f1f803c7d00f1f008c7a00f1e408c7800f1d803c7500f1d36347200f1c76047000f1b808c6a00f19b5846200edf403b7900edd403b7100ed3803b4d01a9f404a7901a9d404a7100e9380da4d00e8f803a3900e8c804a31d785f80797dd745f0079750265c80394e01e5374614c00e514039420161f40587500e1380584dd081300384500e10808d6f02359c03c6f00f1b403c6b00f19c03c6500f18c03c5b00f15c03b6700ed9803b65022d6c08b5a022d5c0ab5600ed3c03b4e00ed2c03b4a00ed1c03b4600ed0c03b4201a9bc06a6d0129ac06a6701a99404a6301296c06a5700e93c03a4b00e91c03a4301a8fc06a3d0128ec04a3901a8dc06a350128cc04a310225bc0896702655c0394f00e51c0893f01e4f40893701e4d40492f01a49c0886f02219c0a85a02a15c0a85600e13c038470220fc0583d0220dc058350120bc0682704205c03b6cd50d500db7cd645f34b464036df34b358d585b0ac0542a40d003d6ed511bb4b45e00ed7403b5900ed5403b5101a97404a5901a95404a5100e8f803a32d4c5780795d01e570079550265480994501617405855590114a8044062df00794401e4f00fb7c0161100583cd695bf5856700f1bc03c6d00f1ac03c6700f19403c6300f16c03c5700edbc03b6e00edb75735bd28d6b55357d48d5803b4f00ed3803b4b00ed2803b4700ed1803b4300ed0806a6f01a9b404a6b01a99c06a6501298c04a5b01a95c03a4f00e93803a4b00e91c03a4300e90806a3f01a8f404a3b0128e406a3701a8d404a330128c67316f97059c0995700e53c03947d444fc0793dd404dc079350124bc0692774c1bda706761c1696305729c1580384f00e11f4f03f0160f74e0370160d40482f01a09c1a81700f17403c55036db408b6a022d980db6500ed7408b5a00ed5803b5500ed5006a5d01a95403a4e00e9080d83e0360c80db6e036db74b35500ed3803b4a00ed1803b4200e93803a4201a8f404a3901a8d404a3101e4f4079350160f405835d315b803c6f00f1ac03c6700f18c03c55036dbc0db6e036dac08b6a036d9c08b66036d8f4a36200ed5403b4b00ed2806a6f0129ac06a6701298c06a5500e93c03a4e00e92c03a4300e90806a3f01a8f40996f02659c0394f00e51c0993f01e4f40993701e4d40492f01a49dd206f69019c0384f00e11c0d83f0360f80583d0160f00d8370160d40d8320120bc0682702605f47466d1d15807b5d01ed6407b5501ed4403a5d00e96403a5500e94403a4901a5740495901a5540495101617405855d1d1bb4745e08adb807b6d062db007b6901ed9407b6201ed8407b6000e9b403a6900e99403a6101a5b40496901a594049610161b405865d2117f4645701ed7c07b5b01ed5c07b5301ed2c07b4700e97c03a5b00e95c03a5300e92c03a4700e8fc03a3700e8cc0695f01256c0695701254c0494b01a51c0693f01a4dc0493300e4bc0392b00e49c0392304a17c12857618128128472941180783f01e0dc0382f00e09c0481f01a05f43466d0d15805b5d016d6405b55016d4403a5d00e96403a5500e94403a4901a5740495901a5540495101e17407855d0d1bb4345e016db405b69016d9405b6100e9b403a6900e99403a6101a5b40496901a594049610861b80786d04a1b0078650261880fc5f03f16c0fc5703f14c05b4e00e97c03a5b00e95c03a5300e93c03a4700e90c0695f01256c0695701254c0694f01a51c0494300e4bc0392b00e48c0985f02615c0984f03e138098470261080382f00e09c0481f01a05f4445fd0915c05b5f016d6c05b57016d4c05b4b016d2805b47d04d1803a5f00e96c03a5700e94c03a4b00e91c03a3f00e8dc03a3301a57c0495b01a55c0495301252c069470164fc059370124cc0392f00e4ac0392700e48c1285f04a15c098470160fc0583700e0bc0382701207c06817d955bf5c56700f1bc03c6e00f1af5b46a00f19c03c6600f18f4d46200f16f4945a00f15c03c5600edbc03b6b00ed9c03b6300ed6c03b5700ed3c03b4e00ed3406a6f0129ac06a6701298c04a5b01a95c03a4f00e93a9e24d00e8fc03a3e00e8ec03a3900e8cc03a320128c67216f96c59c0995700e53c0394e01e5374514c00e51c0394500e5080393f00e4dc0492f01a49dd106f68c19d8405a58815ca405600e13c0384e0161374004c00e11c0384500e1080383f00e0dc0482f01a09c1a817 17 131071 7 127 11 2047 22 4194303
def cc_39_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf486f480f480f009ee04ee00e610e600e600e306cab1c982c882c782c701c700be129a48774677006e9165134ab52ac029030fb30d840b050b000b0000950001 0x37d57c00f1f003a780229d37717c0265c37d56e012d3404b4500e9a808a66df091803a450128f803a3d00f9f37947cdd85f00997000f5a77945e00edb403b6900ed9403b610129b404a6901299404a6100e8f803a3201e5b4079650161b40586500edf377370dd85f0039780225d003970dfd5fb7f56e00f1f803c7d00f1f003c7900f1d77e47200f1c77b470012df404b79012dd404b7100ed3804b4d00ed1403b42de89f803a7dde09f003a7a00e9e403a780229d803a750229d003a7200e9c403a70dc89b803a6a02299803a6200e91803a450128f803a3ddd45f80797d05a5f0079750265c80392d01e4940587d0161d40382d01609403d68dbd1900ed7c05a5f00ed7cdad1936b45c00f5a76b46edbd17803b6d00eda403b6500ed8404a6d0129a404a6501298404a4500e8f803a3201e5b4079650161b40586500f5bc03d6e00f5b77346fdc919f7145fda917770457db915403b6f00edb403b6b00ed9c03b6500ed8c03b5f00ed7403b5b00ed6403b5700ed5403b5300ed4403b4b00ed1c04a6f0129ac04a6901299c04a6301298404a5f01297404a5b01296404a5701295404a5301294404a4b01291c03a3f00e8f803a3b00e8dc03a3300e8c81696f05a59c1695f01e5741695701e5540994700e4fc039370124bc049270321bc0c86703217c0585d03215c058556241280c8472d81180383f00e0dc0482f01209c0c81700f5bc03d6e00f5b408c6f02b1b408c6702319408c5f02315c03b6f00edb403b6b00eda403b6700ed9403b6300ed8403b5f00ed7403b5b00ed5c03b5500ed4c03b4b00ed1c04a6f0129b404a6b0129a404a6701299404a6301298404a5f01296c04a5901295c04a5301294404a4b01291c03a3f00e8ec03a3700e8cc0896f01e5b40896701e5940895f02255c0994700e4fc039370124bc049270221bc0586d02219c0586502217c0885702a1280a84702a1180383f00e0dc0482f01209c0c81703b5b80ed6ddad15803b5d00ed6403b5500ed4404a5d01296404a5501294403a3e00e8c80795d01e5540585d01615408c6a03b1a408c6603b18403c5a00f16403c5802315803c5100ed7403b5501296404a5100e8f803a3201e574079550161740585503b5bf6a56e03b5ac08d6a03b59c08d6603b58c0ed62da51b803c5e00edbc03b6b00ed9c03b6300ed5c03b5500ed1404a6f0129ac04a6701298c04a5b01296404a4900e8fc03a3e00e8dc03a3300e8c80996f02659c0995f01e5740995701e5540994500e4fc039370124bc049270321bc0c86703217c0585d03215c05855032114b504400e0fc038370120bc0482702605f8056fdd159c03c6f00f1ac03c6700f18c03c5b00f15c04b6f012dac04b67012d8c04b5b012d5c03b4f00ed3804b4d00ed1c03b4500ed0c03b4200e9bf6d26e00e9ac03a6a00e99f6c26600e98c03a6200e96c03a5a00e95f6825600e91c03a4600e91403a3f0128f803a3d05a5bc1696702655c0394f00e51c0493f0124dc0392f00e4b40392701e4940c86f03219d8805a03215cb405600e13c038470120fc0483700e0bc0382d00e09c0582503205c0db7c00edb354354d915db6456600f1f808c7a00f1db5a47200f1b803c6d00f1b00ac6a00f1a40ac6800f19803c6500f1936646200f1874a46000f1674c45800edb403b6900ed9403b6100ed6403b4e00ed3406a6d0129a406a6501298403a4e03693403a3e00e8e403a320128c40796d01e5940394e01e5374814c00e514039420161b40586500e1380584dd101300384500e10808c78d891c34714cd0c1336257c00edf35f17c0265c00793cd895b803b6e00ed3803b4a00ed1803b4200e93803a4900e90804a4101a8f404a3901a8d404a31d844f80793d01e4f0079350264c80583d0160d403a60 16 65535 7 127 11 2047 22 4194303
def cc_39_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x848542402120100127f813fc01f218e1af6517b1e15880ea3425082280093f02980f3e1c192bcc9005d8e2ec017600b40e59812c8096400aa103bb30ce20600c035a0003 0xe711f008c74e691739f36401ad32a7348022d1006b400128e006a3401b5b806d6de74da79c36100ed76bb35900ed56a735101a9b406a6501a97404a5901a95404a5101e574079550161740585501ad1006a4400f1bb9a462e64db808b6a022d9aa736200e91403a3901e4f4079350160f40583500f1bfa046b00f19f9e46301adbf9b36e01adac06b6a01ad9c08b6601ad8c06b6201ad5406b4fe60d3806b4d01a9bc04a6b01a99c04a6300e92c03a4701290c06a3701a8d806a350265bc0996702653c0394701a4fc0693d01a4dc079350124bc0692703e1bc0f86703e13c0384701a0fc0583d01a0dc058350120bc0682702605c0bd6f02f5b80bd6b0235a80bd670235980bd6303758806c5e00edbc0bb6b00ed9c0bb63012d6c04b5902ed2406a6f0129ac06a6701298c03a5700e95406a4500e8ec03a370128cc0996f02659c0995f01e5740995701e5540993f00e4dc0492f01a49c1586f05619c0b85f0161740b8570161540b83f00e0dc0482f01a09c09817022dd003b6402e99004a3801a8c003c64022dd003b6400e9b003a6401a8f004a340135bc04d6e0135b40dc6f03719c06c5f01b17406c5703715403b6fe54dac03b67e50d8c03b5f00ed7406b5b01ad6803b5701ad5803b5501ad4c0db4b00ed1c06a6f01a9b406a6b01a9a806a6702299806a6501a98c03a5f00e97406a5b01a96806a5701a95803a5500e95006a5301a92c06a470128fc04a3e0128f41896f06259c0695f01a55c099470624fc0393701a4bc0692703e1bc0f86701a17c068570361280d8470361180f83f00e0dc0682f01a09c0f81701ada00ab6401a9b3902540369f01697c02a95006d6ee411b804c5e00ed7403b5500ed1408a6a0229980ba5502e91404a3e0128f409945032114c1044e495bf9156700f1bc0bc6b00f19c0bc6302f16c03c5702edbc06b6b022da80bb67022d9806b6301ad6c0bb57012d3c04b4e012d3404a6f01a9b804a6d01296c04a5a01295f8f25601293c03a4b00e92803a4700e91804a430128dc0ba360128d41696f05a59c0995702e53c0394701a4fc0b9370124bc049270321bc0c8670561680c8573001580b84f00e11c0683f02e0dc0482f01209c0c81700f1bc0bc6b00f19c0bc6302edbc06b6b02ada80bb6702ad9806b63012d3c04b4e012d3404a6f0369b804a6b01299c04a6301298804a5500e92c03a4a00e91c03a4601290c04a3702e8d804a350265bc0996702653c0394701a4fc0793d0264dc079350124bc049270321bc0c86702e13c0384701a0fc0b8370120bc0482702605c06c6e01b1b78a369e1cd8403b4d00ed1406a6a01a9a408a6601a9878c24601a91404a3e0128f78a670022dd38926c01a99004a3801a8c0bc05400e950bb054e1d9c00ab74e189b006a64e1495006a3c0128d0ba05401b5bc06d6e01b5ac06d6701b58f8b56201317803b6fe20dac03b67e10d8c03b5f01ad7803b5d00ed5c03b5501ad4c06b5201a9bc06a6b01a9a806a6702a99806a6300e95c03a5501a91404a3f0128f804a3d0265bc0996701a57c069570264fc0393701a4bc0692d01a49c0792503e1bc0f86701a17c0685703e114b804403e0fc0383701a0bc0682702605fbf56fedd59c03c6fed11ac03c67ec118fab45b00f15c0bb6fe94db806b6be90da80bb67e8cd9806b63e84d8806b5be5cd680bb57e58d5804b4f012d3804b4d01a9bf9326e0129ac06a6701298f8e26201296f8d25a01a95f8325600e92c03a4a01292403a4700e91804a4301290403a3700e8d803a359d05be5e16702655e4f14f00e51c0693f01e4f40b93701e4d40492f01a49dd506f6ac19d8a05a5b015cb705605613c0384701a0fc0583d02e0dc058350120bc0682707605c0ed7c00f5b36f454dfd5db7f56600f1b403c6900f19403c6100f16404b6d012da404b65012d8403b4e012d3403b4500ed0b7327e00e9e808a7600e9cb8126e00e9b76a26c00e9a803a6900e9a00aa6600e9940aa6400e98803a6100e98003a55da495003a4600e91404a3e00e8f40796d01e5940392d01e4940586d0161940382d0160977d470de49f008a74 17 131071 7 127 11 2047 22 4194303
def cc_39_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x98404b41e5707290594804981a382902b37fc33f611b788d7096a8234c11687cb2835881ab61d550c952b4a01250012604930045881a118917e20d00fc100ee0010c0001 0x4c5c01ad3004b48012d1006b400128e006a3401b9f3ba17c0265c008b78022dd006a7c05a5f009970ee89f008a780229d00da700365f01697001e9b807a6a01e99807a62ea497808a5a0229580da520128f804a3d0365781695200e4e80493900e4d80493100e498039250160b405825ef95fbbe56e00f1f7ad47900f1d7bd471ef0df80bb7d02edf008b7a01ade406b78022dd80bb75022dd00db7201adc406b70ea0db808b6a022d980db62012d3804b4d0369f806a7d01a9f004a7901a9d7bb2720129c404a700369bb9126200e92804a4900e91804a4100e8d803a35ee45f80797dee05f0079750265c80793d01e4d40587d0161d40583d0160d40ab6c01ada00bb6401ad8004a6801a99008c7401292006a400128f003d7e00f5f403d75ec95cbae56a00f5980bc7e02f1f40bc7c0231e808c7602f1d408c74e891cba046a02f19803c5e01317403b7600edd7ad36aed8d9803b5eec8d7406b4ee88d3406b4c012d2804b49012d2004b4602ed1404b4401ad0808b4101ad039527e02e9c80ba6ae2099803a5a00e96403a5601294403a4600e91406a3d02e8e804a390128e3b523601a8d406a340128c65015d00e5540794d01e5140793d01e4d41586a3181981585d00e1540584d0161140583d0160d40bb6c01ada00ab6401ad839f3580129a006a64e14950c505402f5f008d7401315008b5402f1f004a4801a90004a3c00f5f7b257a00f5d803d7502f1f80bc7d02f1f008c7a0231d80bc7502f1d31a472e791a80bc6600f17804c5d00edf803b7deb0dabb336600ed7bb235d01ad3808b4d01ad3004b4a012d2404b48012d180bb45012d1006b42c68d0406b40e509f80ba7202e9ab8426600e96803a5900e95804a5100e91803a4501a8f40ba3a0128e404a38ec48d806a3501a8d004a3101e5340794501e4f4079350561a8c4066016134058450160f40583502f1b00ac6400ed9008d7402f59004b5401ad3004b48012d1006b400128e006a3401e4d006b4c012d2004b4401ad0004a3801a8d3af67eeb95e803d7600f5940bc7e02b1e80ac760371c80bc6502f19003c5e0131740eb7eeb4de80eb76eb0dc803b65012d2804b49012d200da7e02e9c803a5a00e96403a5601294403a4600e9140ba3a0128e404a380368d806a3501a8d004a3101e5340794501e4f407935016134058450160f40583501b5a3a74640375f3a917c01b5a40bc6ee9d17803b6d02eda403b6502ed8403b4501a9b404a6901a99404a6101e5b4079650161b40586501b5bc06d6e01b5b7aa46fea119c0bc5f02f1740bc57e9915403b6f02edac0bb6900ed9c0bb6302ed8403b5f00ed740bb5b012d6403b5700ed5404b53012d440bb4b00ed1c06a6f01a9b404a6b01a99c06a6501298c03a5f00e97404a5b01296406a5700e95404a5301294404a4b01a91c06a3f00e8ec03a370128ce7516f97c59c0b95f01e5740b95701e5540994702e4fc039370124bc069270561bc1586702e17c0585d02e15c05855056128158473081180b83f00e0dc0482f01a09c158170235bc08d6700f1bc08c6b00f19c08c6302b16c03c5701ad9c08b6601ad9406b5b01ad6806b5702ad5806b4fb38d3806b4d01a9bc06a6e0129ac06a6701298c08a6201296c0aa5a01a95c06a5601a93c03a4b00e91c04a4301a8dc06a3601a8d40896f02259c0995705253c0394701a4fc0693d01a4dc079350124bc069270221bc0886702a1680a85702a1580f84f00e11c0683f0160f40683a01a0dc068360160d4058340120bc0682703e05c06d6f01b5b806d6d0231bc0ac6d02319c08c6502317c08c5700edbc03b6d012dac04b6900ed9c03b65022d8c04b6100ed7c08b5b022d6403b57022d4c0bb5102ad2c03b4701a9bc08a6e00e9b403a6c0129ac04a6900e99c03a6501298c08a6201298406a5f02297806a5d01296c06a5701a95404a5302294804a4b02a92806a4702a91806a3f00e8ec03a370128cc0896f0225b80796d01e5b00896701e5940896202257c0895702651c0b93f00e4dc0492f01a49c0886f0161b4088670161940885f02215c0a84a02a11c0a84602e0fc038370120bc0682704205c0bb7c012d100dd6f03759c03c6fe891ac03c67c6918c0dc5b00f15c06b6f02edb806b6d01ad6c06b5a01ad5c0db5601ad3ed634e01ad3406a6f0129ac06a6701298c04a5b01a95c06a4f00e92c03a4701290c06a3701a8d806a350625bc1896702655c1894f00e51c0693f01a4f40693701e4d40492f01a49c0f86f03e19c0d85a03615c0d85603e13c0384701a0fc0583d01a0dc058350120bc0682703e05f9d47c0231d006b4c022d22bb34401ad0004b5c 17 131071 7 127 11 2047 22 4194303
def cc_39_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd919b032a36540c9078f0f1e06285c3098603022dbd2b6856c06778cd079983320650549c19303144a2413ca06064ad4cf598ffb1c8c360c6228031 0xf751f1f123a004b647c26b8022d300251c3e01347be068f6cd300251c00993802d2680560e00641a3db3547b0268f540d0025aa01693401906805a951ec12601692804105004a0900adaa0099380412680160d00652a3d524c0192500260a00941239936e7ba6daf70d54025aa2bb34e7b469af648e80251c80793d013274f5c4d803c9a80793400b07af580e9ea01b00583500b06803ed7002c2200583c0078defe11b9fba35803c677ea8c6fc5189f79b7bec36e7d26d6022da9f21b3808b667bc6c6f4cd88035a7806b4e00d69a01a9bc02535806a670094c601a93c03526803a4b00748e01a91401d1d803a390132de02659c04ca780394701327e01e4f404c9b80793500925e01a49cec0379ae06702b09e00e11de901f80583d7a206e0160d40241780682701302e01b191e71363cb24c7944780128c1e40920dd0541b808836c110036b3004b5e00d4b2f38945e6924bca24100f29a01e5140641a8da0341b2088360110056b700ad620098bc022da8045b300bb5e7966a401a9a80353300ba5e7944a402e9140251f004a3d00f25a01e494064228d704400d6a83581100362f806c570158a6012d380552f808a5b0114ae02a94c05d27806a4b00d48ef2090c03caf80795b00d2ae01e53c034a380794300f25e01e4ac03c938079230150be02215c0642780684701906a3540d00641780b82700f03e01e05c036b780ad6e00dace02b58c056b1004c5e0156de022dac045b380ab630176be01ad6c035abbcf3530094ce01a99802532804a5f7984bc0129740251fbc923e0094760128dc02519804a320132de02259c04caf80695701327e0264dc0249780492d00925401249c0249300792578e24802a1bc0443380c85f00d0ae0321146a02200c83f01706e0120bc0241380981700dadc01b5a4056b1006d610098bc022da8045b3006b5e00d6a40129a802533006a5e00d4a401a8f80351e80792d00f24a03e11469822004d6f009adc0135b403637806c6e00d8be01b1780362d806c5900d8a602b14803628806b6e00969c01a9bc03535806a6900d4ce01a98de293080aa5f0114b602295c05529806a4f00d49601a91c0352180696f00f2da01a59c034b280995f0112ae01a53c034a380992f01324e01a1bc0343700686700d0c402a17c0442b80684f00d08e03e0d46901a00f82f01f04e02605c036b7c6f56e8d8ad71a95a8036b3c675668caac714d5880262f44c36f8886d70f8d9e0a1b1c0735f0076ba01ad6dcb9ac806b570076aafe8d4de81a8806a6f0094d6f189a803533bc42660094c60129240351fb8323e00947601a8dc02519af52320132de02659c04caf80795d00d2ae01e55404c9f80993700925e0264b4034938099253ae0de6b419c07c2f80585d00d0ae016154b80228ca0440d807e1200dc0241780682701302e01ad30025a4004b4400d6800128e00351a00dd7c00dad8e9d150055b400ab6401b4f801a9b1c812a3be57677cacc00f1b5e1234803c657588c2ebd165d51bf008b7a0116ec036dc9e09b700bb6d0176d802ada8035b4806b680156cc02ed94055b200db6200d6c201ad80025a7004b4d01b4fce489c806d37006a6d00d4d80129a403532bc02620094c201298001d25004a4900748c01290401d1b003a3500f2da01e59403c9e80793500b0da01619402c1e805835 15 32767 6 63 11 2047 23 8388607
def cc_39_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x90021c9860600655ad5014c211474500e8b3a00e413900a1128008862200880124044110043040c003000c00300012c04000040000000000 0x7feaf0ff95c0036b600bd6800dac800f58001d34006a641c808838c151fe1b6004b5400947001e4d07102a00583400dcfd0199e80373b405672009add0111fa00239003c6d00d8d401b1a403634006c660078ca01b191fe9bf00ab7a0156ecfecdc801db7003b6d0076d801ad38035a6bcf27a00d4ec01296403527006a4d00d49801a91401d1c80996d00d2ca01e4f403c9a80992d00d24a03e1b40343280f8551c20a80160f402c1a806a5c734adc00f5b4045b5008b660076acfe4d5401d2e806a557348b8fb8df0045ba006b4c54e69001ad10045a0003d7c007ae8fd9191f69be008b7400d698022d20035a22a734000949001a91003522003c6e0078dafd1155f81b6808b6a0116ccf9cd94035a6808b4a01168c01ad14035a2006a4d7e6494fc891803522806a447e08e000f1b0036303eb3787ba6e0022d9153ab73dd56d7dc6d2fb4d8401dae806b590076aa01ad440352e803a5900d4aa00e94403cae80795500b0ba016155f19b2006a447d68f80231d1f51ae2a734c7d0af800f1f0036383e74607326f8022da1f11b0006a7c0074e0f985f1f283e3e336c 14 16383 6 63 11 2047 23 8388607
def cc_39_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xd43fa8034c0e901cb0f96032c06384c6037e1dfe03f807514ea01ac535806b00d4058052f815e02bc01584142e1f1226303828602090612000048000 0x10a11ba13a34c254628488c308d1780262cc224520098a2013140055b500ab6681269ce7cd26009a13f63410154d402a99a1092f004a5983e4a4012945c291f2f723200f29a01e51404c9680992500b0ba01615402c268058458304680131420eb383f34608386d0f64d820d9aa006a341e20a80129520c11e00792400b0480131420cb383f246000d4d105c9820b12a004a3c1e00a90f59f80473d43b679872cf00239da1c339437671868ce00135b801e3e80ac7a0158ec00f1d604237003c6d0078d8e791a401e32c004627ea8c2fc518001dbf003b7d8666dd0c8db6189b6006b6a85e6d201ada0035b342e36500d6c8fecd8a161b0bd33608526ab078d50055a700ab4d0154f402a9d80252cb8424e5ec48401a8f60d11d004a390094710548d80351a806a3400946201e5b403cb280793d00f26a0264b404c9280586d00b0ca5c41547782a00583d00b06b03d5f0046ba003c5c0118b0ff115001e2840b37082669000ed107703240e57c015ae800f17153a2c00ac540078a1028dc2089a4003b440094b001318207abc40e57000dad8ff15a0036b22a756081a8c80129a0035320ed0441d80c800ed1205b3c40a6707348d801ada0035b240935400d4683ac1500373f41267a00dced0419c8026b740c47e0078f402b1d801e39006c6e0078dae611b001dbf40837200d6d400eda4035b4003b660076ca00ed9001db0803b4600768a02e9e80353b004a5900749401292402524003a3e00d47a01a8f001d1a803a320132da01a59401ca680794501325a01a49407c3680686501f0aa3a815001c268058458068e0fa916001e2a3ff37c0116e800ed71539ac00bb540116a10091c1f0a2c003c547fc6f802add001dae008b580156a8a9cd400353a006a4c1d20c800f5b0036b2003b5c00d4c839c110035a2006a440078a801ad1073032403678804ce001b1a0036324014540076d801ad10035220e5054 15 32767 7 127 11 2047 23 8388607
def cc_39_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cfa08a8105e487901bca62356495901640464d0c33d18a9329048c61b2068111244400d10148040410004000c1030008101040400100001 0x1f3f00ae7d007afc01b5f4036be003d7a007af200f5e001ebb003d75007ae800f5ca21ab8c42570015adc0235a8046b300ad620078fd1051f00262f003b7e0076fa00edb801db480ab620076c200ed7401dac803b550076a200e9f80353e806a7c0074f200e9d401d39004a710094e00229a804533004a4900747c00e8c801cbf00797d8802f800e5d401cb900795d00f2aa0264b404c9280387e00b0fb0fc1f001c3a80387200b0ba016154084228f8044878cf90c11a001e32003b6c54e6d000ed90035b042835400947001a8d001daa43c57c8168f900d1c0035bc006b7484e6c801a8d07b832008c5e0078ba00f15404629008b568746aa022d38045a6806a3d00d46a02b1e00563a42d4580078a9094d9001dae006b580076a8a9cd400553c00aa7400947001a8d0046be40a47c8048e001ade0035ba4243640076a801a8d07b032003c5d86c8b50d515801e2ac2b3650076ba01ad68035ab003b550076a802ad38055a680aa5a70e49cbe49080351ec1d23a83246c01a8d553a36004c581ea0a80235e001eb8003c5c0118a001ad507a032003c6e00d8d401b19801e31003b4d01169200ed14045a0804a4970c47cbe08c803ca680794501325a026494b902a8f305400b09a0161140351a4234647386f90c0d71539a641c24800d4880239e001f38003c6c0118c0ff0db003cb600586c1e40a9098d52152323ed37c0096c90b4d70035a63d924882e48801e4d002c1a00db5c84c69801e4d002c1a42b570009ac0fd1142119ac42a35001569906c8e20b11a004c5884c690012d7002c22420124 14 16383 6 63 11 2047 23 8388607
def cc_39_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xc98187330e060c4c181810b0205fc2bb91740ee60cf769e8135226a04b0995051b3dc3d37056e00cf35981ae145b82ab30e3d1b442936308830c0018 0x2b5e0036b84605685768b90d4dc001da645b34000d4b80129417f11845f15c8bc0b8012d522e1a645a1348b0068f60d222d1a23d53488b0688f691622da2a3fe37c0096c800ed700251c4591348ae06803f1f00252400585400b09801b1bc03637006c6d89e6de02adae249b480ab678706c70d0d86321a7803b4d8c4697184d262e9a3803b458ac686f4cd0403537806a6d0094d602a9a80353380aa6600d4ca01292c05525004a4900d47ee2c8f80251d806a37009466bf48c804cb780996701329e01e53404ca380794501327e0264dc024978069270210de02a19e2a82780584d8a808e0161143681f85003700905e01a09c04c0b803d6c00dad0e6559001eb04523580076a80129a00353243c67c0078d8a9d1a003632003c608a069000ed1002534006a640078d8404151cca37006c6a00d8cca9d18801db4803b6100769a00ed2401da2803b4100749201e53403ca280584d00b08b1159f801f3ec5157e011af40235da27ab9003d6e007ada00f5b001eb544e56989aad000f598036b2806d64007ac400f58401eb0004c5e0156f400ede401dbb003b710076cc00ed9401daf003b5d0076b800ed6401daac043520076a2fe0d400553d00aa760074da00e9a802534804a680074cc01a99403532003a6100949200e8f801d1900396d00f2ca01e57403caa80992d01324a00e1b402c3280585d00b0aa05611480022008d7c00d6f001add00351e0ff0640078ba00f156251ab00ab5587869c02ad340452d38a24e5f84840228f80351e806a350114640231b0025240fe05400d8dc00f1a801e33006c620156dc02ad8801da6abb34900768aa9cd0404535008a66011494012925c491f2fb23200f29a01e51402c268058450098a00239e21e338003c6c7348c0ff0db0035b4006b6454e6c1118d500251c006a341fa0a802b9f80473d00ae79011cf00239d80573944b671892ce00135b80563f003c7d0078ea02b1c801e36ba04690078cafdd18401dbb003b758906dc02adb6239b6006b6a0116d201ada0035b300ab6500d6c802ad88045b0808b6088a69c02ad340453d008a760094b2e209397d121008a3e00d47a01a8f00251c806a350114640128c40251800796d00f2ca01e4f403c9a80992d01324a0161b402c328108551f80a80160f402c1a804d6c0078d80131607d82a006c6e0118d402319803631004c590076dc00eda4055b1003b6100769a00ed2401da2803b410114d40229980252c803a4900747c00e8c803ca680794501325a0264940842a8fa05400b09a01611405637008c6a0118cc02b18801e2f003c5a0078b200f16001e2b004c520098a200ed3401da4803b450076820229a80453300aa5a0094b202a95802528803a3e00746401e53403ca280992d01324a02a17802c2e80585c00b0aa02a14802c2680584500f8dc01f1a803e33007c620158bc0231680462b00ac5200969c00e93401d24803a4500748201e5b803cb100895a0112ac0124e401c9700392200b09a0161140841a81683400b8dc0171a802e33005c620158bc0231680462b00ac5200b6dc016db0025a7003a4d00749200e91401d2080895a0112ac0124e401c9700392200f09a01e11404c0e809815 15 32767 6 63 11 2047 23 8388607
def cc_39_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xc183c045bfc2b2f4af0fa36fa148a1019c928fb48b907f32736f6539609253f34f914d0a426b3e5032312b9a2598177914ca096e080507c10589001600000000 0x4b4c01b4780128c005dbe47735c00969801292006d22004b4c00b09800f5f4056bd00ad76007aea00f1f801e3e80ac5e0158ba012de8055bb004b650176bc012d48025a6804b4a009692012d223f1a3004b4501b688012d063c13f004a7a0114ec0129c80253280ba5e0074b400e9580252947d24e00949a03693002525004a490094911f09180252280da440094840129040252000794d00f28a0124f404c9a80492d00f24a01613402c2280482d00b04a0231a804633004b6a0096cc01ad38035a680aa6e0094c401295402526804a4500947a0128d403c9e807935009ade0135b8026b680ab6f00d6d602ada4035b380ab638f46c202ad7c045ad808b570156a60129bc05537004a6d0094be02a9780252d804a530094a40129140251f804a3b00946e0128cc04cb780796d00d2ce01e59404caf80895701327e0264dc024978049270150de02a1b80343380a8620150be02215c0641f80b83700905e01209c04c0bc774680078c800edb0025b4003b640096c00128e006d1a00da340178dd1dd188025b7003b6a0076cc012d8805da700db4d00949a0129140251e804a3900946a0128c403c9e80793500b07a0160d4026b7804d6e009ada02edbc055b580ab678f06c602ed7c01dae80db5b8ec6b202ed5c01daa80db5301b6a20129ac02535004a690094ce02a99802531804a610094ae02a9580252a804a3f01b47c0128ec0251b804a330094640265bc04cb380995f00f2ba02655c03caa80993f01326e0124bc0249380c86f0150ce03217c02c2e80c85700b0aa0320fc05c1b80482f00904e02605c04635008c660076dc012da8025b3003b6201169c022d340251e804a3900946a0128c403c9e80793500b07a0160d4026b7804d6e009ada022dbc01db6808b6b0116d2022d9c01db2808b638e86c2022d7c045ad808b570116a60129bc02536804a5f0094b601296402529804a5100947e0128ec0251b804a330112de01e5b4044b38079650112be02255c04c9f80993700925e01249c0443780886e00b0da0161b0044338058650110c402217c0442b80c83f01706e0120bc024138098170078de02f1ac01e3380bc630176de02edb805db5808b6a0176ce022d9805db180db6200969e012d38025a6804a6f0094d601299c02531803a4b00949200e91c02521804a4100746e00e8d404cb780996701329e00e51c04c9f80793d01326e01e4d4024978049270190de03219c05c2780384701707e0160f405c1b80583500905e01209c04c0b80bc6f8fe8d602f19e3da31804b6f0096d6012da8025b3c793660096c6012d54025a7b8d34e009696012d1c025a1804b420094df1d49b802535804a6a0094cf1cc99802531804a620094aa01293e39127004a4b00749401291c01d23004a430094840265bc04cb380994f01328e0124fc0249e80493701326a0124bc0249680492700f24a0321bc0643380c84f01708e0120fc0241b80482f00905a01209c02c128098178a48dd0c1189cc9b7003b6a0076cca9cd88035a7006b4d00d49a01a9140351e803a3900d46a00e8c403c9e80793500b07a0160d4036b7c6e56e00dada01b15a289b780ab6b0156cf0f4d8c035af803b5d00d6b71c0d64035ab803b5500d6a601ad440253580aa6a00d4ce01a99802531806a5700d4ac01a9540351f806a3e00947601a8dc02519b042320132de02659c034af80695d00d2ae01e55404c9f80993700925e01a49c07c3780a86700d0be0161740342b80585501f07e03e0dc0241780682701302e01b1b80363680ab698786c200ed355d9a4803b4554e68201a9b403533006a6500d47cc0c8c803ca680794500b09a01611609a363ea4607f86d801ada001db22a73600176a80128e00351a10e05400dcfc01b9f40373e006e7600dcea01b9d005739004d6e00d8ec01b1d40363700ac6d8dc8d802ade61d9b8c1236d00d6d201ad96031b0803b4d8da69200ed14055a0806a7d00d4ec01a9d40353a004a5900949201a8f98111900996d00d2ca01e53403ca280992d00d24a03e1b40343280f85521a0a801613402c22808c6a0118cc00edb8035b5006b660076c4022d38045a6806a3d00947201a8d40251880793d00f26a0160f402c1a806c6700d8cc01b194045b7808b6b0116d2022d9c045b1c3936101169e00ed34045a5c6b34901168e00ed14045a1808b4100d4de01a9b403533806a650094c601292c02524806a3f00947601a8dc0251980896f0112ce02253c03ca680894700f28a0264fc04c9b80492f00d24e0221bc0443380884f00b09a02211c02c2281083f02106e0120bc034138098170118dc0231a804633008c620076dc022da8045b3003b6200d69c01ad3403526804a4900d48a0129040351e803a3900d46a00e8c404ca680994500f27a01e4d407c2680f84500b07a0160d4045af808b5b0116ae022d4c0352f804a5b0094a601a8fc0251d806a3700946602257c044ab80993f01326e0124bc0349380885f0110ae03e0fc07c1b80482f00d04e02605c036b7806d6e011ada01b1b8035b7806b6e0076da00edb0035b5806b6900d6ce00ed94035b1806b628d26c31a0d80045af808b5b0116ae022d4c03537806a6e00d4da01a97c0252d804a5300d47e0128ec0351b804a3300d2de01a5b803cb680796c00d2ce01a594034b100895f0112ae0264fc04c9b80492f00d24e01a1bc0343700586d00b0d801a19c02c328068620110be02215c07c1f80f83700905e01a09c04c0bc1146c7c28c002adb0035b4003b640116c0c049000351e004a302180a801b9f80373e806e7c015cf401b9d80373a806e74009adc01b1f80363e806c6e0158da0231b2259bcc373718206da01ada4035b2c0536100769b198d2401da2bfb34100d4fa02a9e80353b006a7500d4e801296405525004a4900949001a8f98011900996d00d2ca01e53403ca280992d00d24a03e1b40343280f8552160a801613402c22c0e47c54e8b918cd6001daa004a488b86890d91c231a2e3da4500156f001adc001daa2ff24000d4780128c22823742d46200d6dc00eda801db3006b6254e69cf68d3402524804a4100d47a0128e40351a804a3101329a02651403c9e8079350dc09a14411402c1e805835 16 65535 6 63 11 2047 23 8388607
def cc_39_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x860842e061700fa236edcb66217184b10f5840ab221540aa6875340298053d1e83373f841fc00f70e7b013d801c450e200710038801a838d302698030888ed3034840034 0x118d4023198025b5004b6600d69c01ad3403537004a6d0094b402a95802526804a4500947a0128d40542d00a85601904801317c0262d804c570098a602ad7c055ab808b4f01168e02e97e4e92d80ba579384a602293c04525808a4701148602a8ec0551b81495f0292ae02253c044a380993702925e02e49c0642f80c85701109e02211c0541d00a83701506c0320bc05c1380c817009ade0135b8026b6808c6f00d8ce02317c0462b808b6f00d6d6022da4035b3808b6393c6c2022d7c045ad808b570116a602ad2c055a3804a6f0114dc0129b64d936004a5f00d4bc01297402525804a4a00948e02a9180251f804a3b00946e0128cc044b78069670112be02255c04ca381493f01726e0124bc0249380886f0110dc01a19c0443100885f0110ae02a1280542380a84601907e02e0dc0241780482701902eb5d1a001e32003b6c0096d000ed90025b0004a3800d4680135bc026b7004d6d0158de02319c0362f806c5d00d8ae03715405db7808b6b0116cf264d8c035af803b5d00d6b6b58d64035ab803b5500d6a601ad4406da580bb470094d60129a802534804a6700d4cc01298c02530804a5700d4ac01295402525804a4700947e01a8f80251d804a370094660128c80a4b780896700d2be01a574034ab80795501328e05a4fc05c9b80492f00924e0321bc0443380685f00b0ba01a15c02c2a80d84a01908e0361180641f80b83700905e01209c0640b803b5d0076ab210d26491a0804a6a0114cc0129680252c80aa5672047c0128c803cae80795500b0ba0161540262800eb6c00d6d0036d91539b04963540094700368d08d02a00bc6c9068c000ed9005daa1190549068d002f19005e2a003b6c0096a84601500641a004a54924adc00f155cc9b7004b550096a802ed3a419a6804a3900f27a01e4d402c1e81583a92206c0160d402c1a00dd6f00dadd25d1b80262f00bb6f0156d602ad9e4a9b180bb5f0076bb250d6e411ac80bb570076ab24cd4e481a880bb450094de0129ac02535004a670154cc01296c0252c804a4900947ee3c8f80251d804a370094660128c804cb78099670132be01e57404cab80795501328a0264fc04c9b80492f00924e0321bc0543380c85f00b0ba03215c02c2a80c84522e0880320fc05c1b80482f00904e02605c01e364864609108b002edb0055b400ab6400d6c1210d6001e3e48d4700176f8022de001dba00db7002d2f845811005e36803c6a0078cc00f19401db7003b6d90c6b522cd5801da6804b4a0094740128e64511b004a3100f27a01e4d40ac2d11505600b07a0160d6442b7003c6a0078cc02f156439b74863620076aa012d280251c804a3100f27a01e4d402c1e8058350076a92115b801e2a806b6e0116d4022d98035b100bb5501769d20cd340251e804a3900946a0128c403c9e80793500b07a0160d6472b7c8c5670078de02f1b805e35803c670178c722518805e2dc8545a0078ae02f15805db780bb6e0176d600eda801db3803b660176c601ad8805dadc8235a0176ae02ed58025a7804b4e00969a0129bc02535804a670094c601296c0252b804a4f00749601292401d23804a430094820128fc01d1e804a3b00947200e8dc01d1a804a3300946205a5bc0b4b380995701729e05a53401ca380b94501727e01e4f405c9b80793500925e01249c0643780c86702b0b403215c8a02b00b84f01909a00e11c05c2280b83f00b07a02e0dc02c1a80482f00904e03205e56ab7cab5670178df2a51ac05e33ca546393e8b602f15c025b7804b6d0096d6012da8025b3c9a3660096ca012d6c025ab804b4f71c69c012d2c025a3804b430096840129be4c137004a6d0094b60129680252bc8f25600949f20493802525803a4a00948e00e91802521804a4200947e0128f80251e81696f02d2ce02655c0b4a780b94700927e0124dc0249780492d00924e01e4940643780c8673160b403215c8982b00c84f01708e0120fc0241b80482f00905a01209c02c1280c817015afc00f5f401eba80ad720078ec00f1d405e2f00ac5d0096f4022dd8025b280bb5e0096a4022d38025a680ab4c009692012d14025a1004b4100968002a9f80253d008a760094e401299405d2f003a5a0074ac01294804527004a4d01149801292802524804a4801548c01291406d22004a4200948201290003ca680794500927a0264d40249680792500b09a01611402416805825 17 131071 7 127 11 2047 23 8388607
def cc_39_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xded96ce53385f9410bc9b5b266bc3b3c449610486562e2b0d9382493c0a5c92ec9375362a48a51d0e7c25364f950c4a0104e04220a098f0470a1f880dc406e0033080033 0x4e7e009cfa02b5fa622be00ad6e0078fa02b1e401e3acc34710118d402319801e2a80ab7e01d6fa03adf0035bd00ab7900d6f001add8055ba806b740156e5304dc65f9b800ab6e0116d4022d98055b1003b550154fc0369f405537004a690154c40129840351e804a3900d46a0128c403cbe80797500f27a01e4d40543f00587d9660f80161d40543900583d00b06a00f1b802635003c660078c4022da801db3003b5900769202a9b80253480aa620094c201a93401d24803a4500748201e53403ca280584d00b08a0139f80273e803d7e007afa00f5f0036bd003d7900daf000f5d801eba803d74015ae400f5c65eab8003d6e011ad400f598056b1003c5e0076fa00ede401dba803b710116d400ed9801da480aa7e0174fa02a9b80253480aa620094c201a97401d2c803a550094a201e5f403cba80795d0072aa02a1f802c3ecb207c00b0ea02a1c802c2e803855009adc0135b40362e80ac550116d4022d98035ad006b560094d401299801d2d004a5600d47c01a8f40542500a846009ade0135b8026b6804c6f0098be0131780262e806b6f00d6ce022d7c045ab806b4f00d69a01ad1c055a2806a6f00d4d601a9a403533806a639764c202297c0452d808a570114a601a93c03525806a4700d48602a8ec0551b80696f00d2ce02257c044ab80694f00d28e0264dc0a49781492700d0de01a1b8034338068620110be02215c0342780684701507402a0dc0541b00f82f01f04e03e05c02e3700fc660078c402317801e2d004c560078a402adb4055b2803b4d01568a03e9a801d33008a5a0074ac00e91801d2280394d00929201a51401ca080692d00724a00e13403c2280ac6d0158ca03eda807db3008b5a0116ac00e9b807d33005a620074bc0129680252b008a5201549402a9180351f006a3d00d2bc022548054a500694600d27a01a4d40349680392900d24a01248403c168078250098de0131b802636804c5f0118ae01714c035b780ab6d00d6ce01ad9402daf80ab5d0156ae02ad54045a7808b4700d4df2e49b403535806a6900d4ce01a99403531cb826100b4be03e96c07d2b805a5301149e02292c04523808a4301547602a8dc034b780696e00d2da01657c034ab80495300d29e01a538024a5804949009286022508024a080493b01527401a4dc0349b00692f00925601a49c0249180686f0250da01a19c0343280585f01f0ae02213c0442380983702905e05209c0240f8068170118be02315c05629805b5e01f4be03e96c07d2b80fa5301549e02292c0452380aa4300d2be01a55c024a980694f00929601250c0349780492b00d24e01248c04c2f80f85e0130ae02614804c2780884701305e02609c0240f80681700b8dc01719801e31008c5e0078ba016db4055b2803b4d01568a02296801d2c803a560074a200e91801d2280394d00929201a51401ca080384d00f08a0171b405632803b5d0116b4022d5801daa805a6e00b4cc01698801d2f003a5d01549402a9180451f008a3d00d25a0124a40349280492100f05a01e0940562f008b5a0116ac00ed1402d37005a6a00b4cc0169880552f008a5a0114ac02a94801d2280692d00925201a4940249080782d00f04a00f1b802e35003c6600b8c400f1780462d003c560158a400ed380452d003a5600747201a53401ca480394500928201e13401c22804c5f00b8ae01714c02daf805b5d00b6af2d8d54055a7808b4700b4be01696c02d2b805a5396a49e02292c04523cb42439664772c88dc02caf8059570092a601a53c024a58069470092860124ec0349b80692f00925601a49c0249180585f00b0ae04a13c0442380983702505e04a09c0240f8068170118d402319801db7004b6a0096cc022d88055ad00ab5600d69c01ad3403537008a620154b401a95803526806a4500d47a00e8e40351a804a3100f27a01e4d40542b004d6f009adc0135b40363780ac6d00d8ce01b1940462f808c5700d6de056db4035b5806b6900d6ce01ad94035b1cb03610116be022d6c045ab808b5301569602ad1c03537806a6e00d4da01a97c0352f004a5b0094b201294c04529004a5100949602a92803523806a4600d47e0128ec0351b804a3300d2de0525b4034b38069650112be02255c04ca381493f02926e0124bc0349380686e00b0d802a118026b7804d6e009ada02b1be69236806c678ce8ca02b17c0462bcd136f0076da01adadd21b4806b670076cb340d8e641b0cc635f0116b6022d5e629a9cbe34b97868e01a9be5d13749826d00d4bf2e89780252d804a590094a726894802528804a4b8f249401a91de2123006a3f00947601a8dc0251981496f00f2da01a59c03cb281495f0112ae02651d2889fa4413700925e01a49c07c37cb706e00b0db2c41b00343380586595e0c404217c0442b98c04a02108e4741183781f85303700905e01a09c0ec0b808d76011acc00f1b405634803c659448c3291164025be804b7a0116ec012dd4025b6804b6a0096d2012da0055b3004b650156c8e48d38025a100aa7e0094fa02a9b802536806a6c0094ab25c95247127003a4a00748c0129080251f004a3d00f2da01e5940249680792500b0da016194024168058250096a123497001d2a00da4c00749003691002520008d7e011adc00f1f40463c803c759588e2012df4025bc804b750096da012da8045b3004b6572269c012d080453f004a7d01b4f80229b802536c8c24e00749400e91802521004a3e00947a0225f803cbe81697c00f2ea0225c80249680792500b0fa0161d4024168058250118dc0231880562d00ac560096dc00eda801db3004b620156b402ad58035a7003b4a00768c012d0802535008a6601749c0129080451f004a3d0074720128d402519003a3100746001e4f403c9a80a85a0150ac0160f402c1a808d7e007afa00f5d4046b900ad6a015acc00f1d801e3a808c6a0158cc02f1780462e804b7d0096f4022dd8025ba80bb5e0096a4022d38025a6808b4c009692012d14025a1004b410096800229f80253e804a6a0154cc02e97801d2d003a560094a402291802522caa24400947c0128f403ca680794500925a01e4940543500a86600b09a0161140241680582501b4d800e9a006d32004a6092c4a922c93001d2211c0540096992289700351e004a300096d4012d98035a7004b4200d4dc0129b40252d00da5601749c0129080351f004a3d00925a01e49406c2d00d85600d07c01a0c802416805825007afa0235e8046bb003d750078fc00f1f6512354a84660118bc023174025be804b7a0116ec012dd405daf004b5200969a012d28025a4804b4894e68c012d16531a2004b419324fc0129f4025354952660174bc0129764492e003a5a0074ac01295401d2a004a5263449c01293403526003a4a00749200e92001d23004a4500748801290802520804a4000947c0128f403ca680794500925a01e4940ac3511b06600b09a016114024168058250078c922097001d2a48424c01d488012da0035b2006a6c0094d001a9900253048724c007488012d20035a248625c0074a801a93002524006a4400948000f19005db24a135c0096992919f8056bd00ad76007acb28d1f80463d008c769448e400f194025be804b7a0156ec012dd405daf004b5200969a012d24025a2804b4101b4fc0129f405d2f004a5d90a4b800e96801d2b004a550074a801294a50127004a4d90449801292802524804a4801d48c01291407522004a420094820129000251f004a3d00f29a01e5140249680792500b09a01611402416805825 17 131071 7 127 11 2047 23 8388607
def cc_39_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc22dbe46ad654e11a700538028c21214a8a4cc2855e956d2455c59a7ad1086a830241011e24cef0477013b011d604a194439a155904eb816220a0205000220c11000011 0x4d6f009adc0135b40363780ac6d00d8ce01b1940462f808c5700d6de00edb4035b5806b6900d6ce00ed94035b1ace3610116be022d6c045ab808b5301569602ad1c02537806a6e0094da01297c0352f004a5b0094b201294c02529004a5100949601292802523806a4600947e0128ec0251b804a3300d2de01e5b4034b38069650112be02255c04ca381493f01726e0124bc0249380686f00d0dc0161b402c3600686700b0ca01a1880442f80885701509402a11c0542300c83f01706e0120bc0241380c8170118d40231980562f003c5d0078aa02b148045b5008b660096bc00ed7401dae003b550096a40128e40251880583d00b06a02359c036b3008c660098bc02adbc045b5808b670156c602ad7c01dae80ab5b9b66b202ad5c01daa80ab530156a3374d2402537804a670094c601296c0252c804a4900947e0128ec0251b804a330132de02259c04caf80795d0132ae01e55404c9f80993700925e01249c054378088670150be0161740542b80585501908a4941100641f80b83700905e01209c04c0b808c6a0118cc02adb8035b5006b660156c402ed54055a700ab4d00947a0128e40251a804a3100f27a01e4d402c1e805835009adc0135b40562e80ac550116d4022d9a6d1ad00bb5600d4d401a99a6c92d00ba5600947c0128f40542500a846015ade02359c01e37808c6b0118d400f19c0463300bc630178b600f15c01db7803b6e0116d601ada8045b3808b660176c600ed8805dadcdb35a0176ae02ed58025a7804b4e00969a0129be6c137004a6b0094ce01298c02531004a5b0094b401295de492b004a4f00749601292401d23804a430094820128fc01d1e804a3b00947200e8dc01d1a804a330094620525bc044b380995701729e00e51c05c9f80793d01726e01e4d4024978049270190de02219c0ac2d00c8572480ac02e13c01c2380b83f00b07a02e0dc02c1a80482f00904e03205c01e36808c6a0118cc00f19401db7003b6d0156b402ad58045a7008b4d0094b402a9580251e804a3900946a0128c403ca480794100f27a01e4e403c9a80a85a0150ac0160f402c1a80ad6e0118d402319801e2a80ab6e0116d4022d98055b1003b5500947a0128e40251a804a3100f29201e50403c9e80793900f26a01e4c402c1e8058350158be02315c05daf808b5b0116af358d4e6a9a580bb470094be01296c0252b804a5300949601292802523bc724600947e0128ec0251b804a3300f2be01e56c03cab80794b00f28e01e4fc03c9d80793700f2660124bc024938049230190be02215cc802500c84724608c0320fc05c1b80482f00904e01e07c03c0b80ad6f011ace02f1bc04635808c679cc8c739116c05e2b804b6f9be6dc012db4025b3804b650096c6012d88025ad804b5a0096aef18d58025a7804b4b00968e012d0c02533cde2660094ca01296c0252d004a579b84ac01293e6b927004a4b00749401291c01d23004a430094840128fc0251f004a3d0292de02259c04cab81694f01728e0124fc0249b80492f00925a0124a80249380492600f24b3504900643780886731e0b403215c9102b00c84f01708e0120fc0241b80482f00905a01209c02c1280c817009ad60135a804633006c560156de022dac045b380ab630156be00ed74055ad80ab590156ae00ed54055a9cbf35198869201a9bc02535804a6300d4be01a97403522806a3f00947601a8dc0251980996f0112ce02657c03cae80995700f2aa0264fc04c9b80492f00d24e02a1bc0443380a85f0150bc01617402c2e00a85700b0aa02a1480841f81083700905e01a09c04c0b804e7e009cfa01b5f801ebeace57c011adc00f5a8026b3003d620158fa01b1d401e2e80ac5500d6f400ede4035bc003b760076ea00edd001db8808b6a0076cc00ed5801daa806a7e00d4fa01a9b802534808a620094c200e9740252c806a550074a202a92803523006a3d00746a0525f4034ba80395d00f2aa01a1f807c3ecb907c00d0ea01a1c80ac3800385d00b0aa02a12805423004e7e009cfa02b5f4036ba803c7d00d8f401b1e40363c006c760078ea01b1d004635008c660076fc00edf401dbe003b6e0096d4012d98045b100ab5a0156ac01ad38035a6806a7e00d4fb2ec9f003537004a690114c40129840552d006a5600d49a01a9140351e803a3900d46a0128c40a4be80697500f27a01e4d40343f00f87d9700f801a1d4034394b00700150b402a15802c1e8058359808c802ad72601ac120054007adc0235a8046b3003d629808bc022da8045b3006b5998469201a97401d2c806a550074a201e57403caa80585d00b0aa0421148f822014b5c00f28801e4f007dae00584400b07802b5bc046b3803c6f0118d60231a801e33808c666328c730d16c01e2b803b6f0076dc012dac025b5008b670096ccc64d8c01db14cf35b97e6b5338d5e669ab006b4f00d69c01ad3403537cbb26e0094d601a99c02531c9e2620094b71e89680352bbc525600d49e01a93401d25803a4700d48a01290c0351f806a3d00747600e8e40351b806a3500946600e8c40a4b78089670132ae94853c01ca3ccc13f00f27b32c4dc03c9a80492f00d24e0421bc0443398e05a0210ae4781580ac2780384799407e0160f66481b80583500905e01a09c0ec0b808c6a0078cc00edb8025b5003b660076c402ad68055ab003b4e00769400ed1801da1008a6e0114c402a9680552b006a3d00747200e8d401d1880793d00f26a02a1680542b00583d00b06a0139f80273e808d7e007afb31d5f0046b7003d6d0158fa0231d405636808c650078ba02b15401dbe803b790076ea00edc4045b5003b690076cc00ed8401dab003b550114fc02e9f404537004a690114c401298401d2e804a5900d4aa00e9440552500aa4600f2fa01e5d401cae8079550110fc0161f65a83e0058750110e40421b40443280385d00b0aa02a12805423004e7e009cfa02b5f4046ba803c7d0118f200f1d58ca38803c6d0118d402319801e32808b7e0176fa02edf001db7003b6d0156b402ad58045a7008b4d0114fd2649f404537004a690114c40129840552d00aa5600d47a0128e40351a804a3100f2fa01e5d403c9e8079350110fc0161f65a03e0058750110e402a1680542b00583d00b06a0231a804633003c5d0158b402b15801e2a808b6a0116cc00ed74035ad006b560076aa00ed500351e806a350150bc02a14a611b2006b4c9846c802ad70035a6008c6a0118cc02adb8025b5004b660156c5300d54055a700ab4d00d47a0128e40351a804a3100f27a01e4d402c1e805835 17 131071 7 127 11 2047 23 8388607
def cc_39_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xe237df06dd83dd80dd80d88ad880d488d401d008d000ce04cd81cd80cd80c413aab3a6099e8f9e0199897eb65dc25c03452e43832ab22805278127801c960039 0x239f401f3c803e75009ce200f5f8036bead657c009adc0135b406e3e803c7500d8ba03715401dbf003b7d0076dd3fcd8801daf003b5d0076b800ed64035a9003b5100d6a0036d2801da3003a7e00d4fa01a9f001d3c803a750074e40129c40253800ba6a0094d201a99802530806a5600d4aa00e8f80351e806a3c00746a00e8c803cbe80397500d2ba06255402c3e80387500d0ba03e15406c2500d8460158e93ed1a001e324f236801d6c800ed5001eb24f436400d6993ed5ba7c2374f64620078aa00eda801db34fa35500d69a01a93403522806d6c009ad0013590036b04f83680076c80129600352a006a349ec8d000f190035b6004b680096c801ad800251c006a349e86c8036d70035a60079340076a93c95b8025b7008b6a0116cc012d8a789aa80db4e01b69a01a8f40251c806a3500946201e4f404c9d4f013600f26a01e4d002c1e805835009cfc0139f67eabf00ac7a0158ec00f1b406e354fc4699f28d003719801e32803c6401b8c200f1567b9bf008b7a0116ed3d4dc8035b700db6d00d6d8036daa799b4cef36801b6cc03ad94075b2006b6201b6c201ad8001daa80aa7a0094f202a9d80253880aa660154ca03693984121006a3d00947201a8d40251880796d00f2ca01e4f403c9a80586d00b0ca0160f402c1a804e7c0078d80131a001e32003c609d66d000ed9002524006a440078dc00f1a801e33004c620076920129a402530806a4d00749200e91401d2080794d00f28a01613402c22806a44007add3ad58801e2f003b6a0076cc00ed7806dae806a5d0074aa0139f80273e803d7e011af400f5da76ab9003d6e007ada00f5b006eb5003d699d8ad000f59801eb2803d6400dac400f584036b0003c5e0156f400edd801db680db6a0076d33a8da001db3003b650076c800ed8401da480aa7a0094f202a9d80253880aa660154ca00e9780352e806a5c0074b200e95401d29004a510094a000e8f801d1900796d00f2ca01e57401caa80586d00b0ca01617401c2a804d6f009adc0135b699a37d2e46700d8bf1bd17406e2bd2c455a4c6df494dae901b3d1a36300d6be00ed768b9add003599fc6ae00ed54035a9ba13519dc6973a4d1c02535cdf26a0094d201a99e5d133004a630094c201a95e5d12b4de25500949601a91c0351fb9323e00947601a8dc02519b052324f02de98459c034af80795d0312ae01e55404ca3a5313f48c26e0124bc034939da06f36e0ce01a17c02c2e80f85700b0aa644128ba0239260460e007e1540dc0241780682703b02e00f1f0045ae004b4c007afa0235e8046bb003d750078fc00f1f40563500ac660118bc023174045bf004b7d0096ea012dc8025b500ab6600969a012d24025a2804b410114ec0129d40253500aa660174bc00e96801d2b004a529ce48c01291663922004a3e00947a01e53403ca280492d00925401249803c92cd61240150d402a19802c2680584500905a01609405db200ab5c00969802b9f8046bd008d76007aca02b1f80463d008c760158e400f194055bf004b7d0096ea012dc8025a6804b4900968a012d040553b004a750094cb37499005d2f003a5a0074ac01294a72927004a4d9b649801292802524804a4801d48c01291407522004a420094820129000251f004a3d00f29a01e5140249680492a00924c01e4966a89200584d00b08a0120b402c12806c6c9c24c93689326c91e004a300094a80135b4026b5004d66009aca0131b802636804c5e0098ba01ad34055a2cd92699c44c201a9367092480ba4500d48201a5340a4a280684d01908a02a0e80541b004d6f009adc0135b404637808c6700d8be02b1740562b80ac550116de022dac045b3808b6300d6bf38cd6c05dab806b5301569602ad1c02533806a660094ca01295e7012b004a559364a801292c02523804a3f9b047c0128ec0251b804a330094640225bc044b380695f0292ae02651c0a49f80b93700925e0124a8024938049260110de02219c0342f80c85701509402a11c0542300c83f01706e0120bc0241380c817 16 65535 7 127 11 2047 23 8388607
def cc_39_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x988294889284908472bc70846e8453374e894e804d824d80490949004881428c3e093d813d013d00349134803303318331012910280227812682260102480004 0x1315002c22003d6ca3cad003b590036b042846ca1a6d000ed909602250c4680096d0012d800351a50b4680094d001a9800251e004e7e009cfb0f55b68fab2803c7d0118f40231d801e3a803c6da308d54391a6852344ff4660078ca00f1918d230803b7e0076fa00edb801db6803b6c0096d4012da4025b4004b660076ca00ed90035b131a36100d6c13d4d6a8e9ab008b4e01169a0229e80253c808a760094e202299804532b9424e61448401a8f68e11d004a3900947146c8d80351a806a3400946201e5b403cb280793d00f26a0161b402c3299405a2560ac0160f402c1a806d6c007ac000ed900352a003c640076d801ad800351a004e7e009cfa01b5b406eb2d1947ea308e401b1b801e36806c6c0078ca01b18803630806c6001b8b4037158025bf008b7a0076ec012dc801db3003b650076c8036d6806dab006b4e00d69b38c9e80253c806a760094e201a99803532806a4e00d49a01a93003522b0924200d47c01a8f40351e003a3900d46ac248c802518804a3000d2da06259403c9e80793500d0da03e19406c2d00d85600b07a0160d401e364f64609f68b0012df15f1b600ab680156c8012d82791ac004b5400b06800f1f28aa3800bb7c0116f000edd28a1b8004b6ca0c6a944c5f0035362d756e007ada00f17688a2a803b6a0076cc00ed5a881aa803a5d00d4aa05612895023003d7c007ae800f1f001e3a003b4c007690012d000251c006a3425208801a8d16ca36803c6a0078cc00f19401db7003b6d9ec6b5434d5801da6806b4a00d47b4308ea8591b006a3500d46864c1689402b4f146401b6b94244d0036344fa4589e26b00131815f2b7003d6a007accb1958a832334f145e00d6b33d0d240352e803a5900d4aa00e94403cae80795500b0ba0161540c5ae00794400f27803ed7002c2200583ca2cadf44959c01e37d0f46e6428d600f19e87231d0a4629f88b73e516801e2bcea4565b06de012db9909b5803b6a0076ce00ed98025b1804b62a106b73bcd6a839abd0535600d69e01ad38035a6806a6f0094d601a99c02531804a5b00d4ae01a93c03526803a4b00748e01a91402521806a3f00d47a00e8ec01d1c806a3700d46a0128cc01d18a7916f4c42ce02655d2a8a7803947a0827e01e4f68189b80793500925e01a49ced8379b80673240b45d415c9382b01584f00708f4080fc02c1ed0103700b06a0120bc0341381d8175aeaf800ed7001da8006a34 16 65535 7 127 11 2047 23 8388607
def cc_39_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xb25b530c6930b4980a303d120e880329b58a94bf2c5c46accab664031639840eb8935293a82250e6686814300a0c1905027f862fe011cc4890a391716cb8885c067c0006 0x16695b801e37d9946bb308d400f19ecba335944630078aa03adbec99b758c36bb146d403ad9ec49b3585363ad66c400ed5677137ce426b97c4cf27c98dd5927803a4b00748ec4890ead91fb9723d01d4760128e40751bd59235a904660128c404cb780996701329e00e51c04c9f80793d01326e01e4d404c978099273ba0de6fc19c3b027803847a7e07e0160f40741b80583507005e06409c04c0b803c670078cc00f19401db7803b6d0076ce00ed9401db1803b4b0076920229bc04535808a690114ce02298c05d30808a4f00d49a02292c02524808a4700d48a02290c02520803a3f00747600e8dc01d1980896f0112ce02253c03ca680894700f28a00e4fc01c9b80992f01324e0221bc0443380884f00b09a02211c02c2280383f00706e02e0bc084138098170178f8013172759a400ba5800d4a80135e001eb8004c5c0174e001a93005d2053b05c02b8f8042d2002c2a00584c0078de00f1b801e36803b6f0076da00edac055b5003b670076cc00ed9401dac803b4b01569400ed267693780aa6b0174d202a99c05d3180ba61a7849e01a93405d25804a49a7448e01a91405d21804a4100747e00e8ec01d1b803a330132de02659c04ca780794d01328e01e51401c9f80393701325e02649c0843780a867a7209e0161369c02380584500707e00e0dc05c1781582701302e00f5bc01eb7003d67007ac602b58801e2f003b670076cc00ed9401daf803b5e0156ba02a9bc04535808a670154c600e97c01d2d803a570074a60228fc0551d80aa370114660265bc044b380395f0072ae0224fc04c9b80992f01324e02a1bc0443380385f0070ae0220fc0541b80b82f02104e02605c036b780bd6e00dad601b5a8036b3808d6600dac601b58801db7803b6b0076ce00ed8c01dad803b5900d4de01a9b802535806a670094c602e98801d2b803a560074aa00e8ec01d1d003a3700746c00e8cc04cb780996700d2be01a574034ab80795500727e00e4dc0249780692701f0de03e19c0342f80585d00d0ae01615401c1f80383700905e01a09c04c0b803d6f007adc00f5ae9eab5003d67007acc00f58e9bab1003c5e0076de00edae9b1b5003b670076cc00ed8c01da4ce926f0174d72f099c05d31803a5fa6a4ba00e96c01d2c803a570074aa00e94c02528803a3f00747600e8dc01d1980996f0132ce00e57c03cae8039570072aa00e4fc01c9b80992f01324e7701bcde83380385f00b0ba00e15c01c2a80383f00706e02e0bc0ac13809817009cfc0139f4026b5004d69009ad00231d806e3352d4640118ad4acdf4055ba803b6da2c6d200ed9406db0803b5d0156b200ed567a9a8cfd3490114f40129e40453b004a710114cc0229940552d004a590094b002a9580352a806a540094a20368f98891900796d00f2ca01e57403caa80586d00b0ca01617402c2a808d6e00769b4c8d2401da2d143410114d40229980252480da3e62046401e53403ca280584d00b08b4551a001e32003b6ca286d003ad90035b030f24000f8dc01f19803e31004c5e0098ba00e93689924803a4501b482022568024ac8089560092a2022518044a280d92e02d24401613402c22808d7e01bafb4c55f0026b7004d6d0118fc0231b801dbe808b790076eb4c0dc6951b6808b650076bb448d6401daa80db510094f201a9d402538808a6a0094d202299802530808a560114aa0368f98711900897e00f2fb4bc5f003cba80897200f2ba01e55402c3e80587500b0ba016156791b480db610114b40229580552500aa4600d48a0368f986919004d6b009ad201b1ba96a2f00db6f0076da036dae779b480db670076ca036d8c06db0d2935f0156b602ad5e8f9a9806a6700d4ca01296c0552d006a570154ac01294c03522806a3f01b47c0128ec0351b804a336184640265bc03cb680996700f2ca02657c04cab80993f01326e0124bc0349380d86f00b0da03619c02c3281085f0150ae1c40fc2d81b80482f00d04e02605c0273a004d6401baf800f5e2942ba003d700094b001a95003cb600ed7c00daf14a15d0036b85113580076a80139f80273ec9957e007afa01b5b801eb6806d6c007ad400f5a401eb4004d66007aca01359001eb1003d61007ac14ad1f69523ac5146da528ca00f17693a2a808b7a0076f200edd801db8803b6da326d400eda6879b4003b660076ca00ed9001db0803b560076aa0229e80253c808a760094e202299804532803a5d0074b40129640252c003a5600d4aa01a95001d28803a3e00746401e5b403cb280395d00f2aa0561f40ac3a80586d00b0ca00e17402c2a81584a25a08c0139f80273e80ad6d015aca0231f801e3e803c750118e400f1b590a34803c657448c202b1680562b003b760076ea02ed98045b280bb640116b402ad5a4c9a7008b4d0114f40129e40453b004a710114cc022995ca92730b24201147c01a8f40351e004a3900d46a0228c802518804a3000f2da01e59403c9e80793500b0da0161940542d00a85600b07a0160d4025b8003b640114c801a8f001d18004d6e009ada02b1640562a80ac510076ba00ed6401daa803b510114d40129a404533004a610114ac02295401d1f003a3200f2ba01e55402c2e80585501509c02a10803e37007c6600f8c40131780262e80ab4d01568a00e93401d24803a45007482022568024ac8089560092a2022518044a280392e00724401613402c2280a83a01506c0171b802e33005c620098bc01317402db680ab6501569a02ad1401d26803a4900748a00e904044ad0049590112ac012544044a300894500725c00e48803c26807845007cfc0239f401ebf52457d954af80135b8026b6803c7e0158fb48d1f001e3a803c720158da0231940562e80ac550076fc00edf401db7003b690116c400ed8401dae803b590076aa00ed44055a5003b460074fc01a9f40353e003a790074ea00e9c802538804a700114d40129a404533004a610114ac02295401d1f003a320072fc01e5f6910be0039750072e401e57403caa80387e00b0fb4841f001c3a8038720210da02219402c2e80585501509402a11806dbe004b7801d6e802edc00251c006a34 17 131071 7 127 11 2047 23 8388607
def cc_39_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x910522022e5bc666fa4adc94c3a7c74f029231124a240448089011201f8b3e827d00fa01ec23c8468447f48e461c0232186400c80188229204a20025 0xd68801a912afab700ec6eabc8c400f154045b5008b66aba6aa03a92806d23006a4500d4895a99fab4abd00ed76007aca03b1fab3a3d00ec76acc8e400f196b01bf00ab7a0156ec036dc805db280bb6401d6bc036d76ae1ae004b4e00969a012d3007525004a4901d49003691803522806a440094820368d806d1a80994d01328a01e4f403c9ad4004d01d08a0160f402c1a806b6e00d6da02ad3801da5003b4601568401a9b403532806a4e01d48401a8f40251c806a3500946201e4f403c9a80583d00b06a00f1bc07635803c6701d8c601adbc035b7006b6b0116d401ad9c035b3006b63ab46c400ed2c01da5006a6f0094d601a99c02531806a4f00d49c00e92c0252180ea4200d47e01a8f80351e80996f0132ce02653c01ca380693f00f27a01a4dc0349a80492f00d24e03e1bc07c3380e84f00708e01a0fc0341f00583d00b07801a0dc02c1a80683200905e01a09c04c0b803c64aa64f802a9d15213600aa6401b4b9538490075aa55227c0114e8a889900452600da44a9a24801a912ab22e004b4801b6895449f00453a2a126400d49801292006d22004a4002d28952c490025a400db44aa04f802a9d003526004a48015488012902a509255357c548ad95491e006e34003c64aa26f1540dc0055b600db680116c801ad8001daa54c13800f2680128e006d1a54e56ea9a8d402f19801e2a80eb6ea966d403ad9aa51b1003b5500947a0128e40251a80793d00f26a01e4c40641e80c835ab0cfd55d5e805ebb003d6501d8fd5551e80763b5544720078ca012d34025a5004b4900969003ad18025a280eb44a9e4fc0129e80553b004a720094caa8099005d2f004a5d01b4b803693802526806a4c00947c0128f404ca680994500925a0124a802493007925a922480321340642280482d00b04a00f192a21be00ab7402b6d802ad90085ae54336ca848f802b1d00862e54636400b6980160d2a19aa54457c02bad80431e008634003c640216f1508dc0045b2004b4c00949001a91002c1a54767e021af403b5d801eb280ec7e0218f403b1daa2a39003c65a826fc016de8055bb005b7200b6ca056d90075af005b5d0216b95009340652480ea450194820168f40251c80da3500946202653404ca280593d00f26a0161f801c2b00584600b0880160d802c17005816 15 32767 6 63 11 2047 23 8388607
def cc_39_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40fa03c83d05e807013801b82dc06e03605b00d416223083840b82dc02d04a714631e14f005491650b005802c01600b00016000 0x15f40f2be92a57e36400969801a8f2bc91857c04caf04a95e88f2ba8925730240094715e08d00251c5752340094715cc8d0025a4579344aa04f95dc992bb12e006a4cae82495c8092a19b6570464a846f95bcd90085ae005844ada6c80160f001e3780ac6b0158d400f19c0563300eb6f01d6dc03adb6c21aa80ab4f01569c02ad367a93780aa6b0154cf28898dd6127803a4b00748ec4c90ec091f806a3dafe4760128e6bd91b806a35ae24660128c404cb780996701329e00e51c04c9f80793d01326e01e4d404c978099270210de02a19c3b827803847adc07e0160f6b601b80583507405e06809c04c0b803c64aca6f802add005db600ab64abe6b95911f00463a00bc6401169158cd12b123e008c7400d698012d2005da2006b4000947001a8d2b409a56147c0158e9579171cf9b2006b4c00969002ad10035a0004a3800d4695955f005eb6564478ac68d000f192b11bc5613700156d802eda0045b2004b60 13 8191 6 63 11 2047 23 8388607
def cc_39_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x96404a61a5301268682623aec9ab58bd315d032e4094a508c324502228010c10860040061e040c8505d8d22198a6d44e0a25040f86030980c18060002c08081c03020003 0x59f57cb3c8b000f150055b24f23580076a802b19006d3e59c25c0074a921093001d22003c6f0158d602b1a801e3380ac66b2c8c600f17c01e2e80ac5b0158b400f15c0562b003c55b108a603adbc075b680ab6b0116d402ad9c045b300eb65b106c600ed7c01dae80ab5b0116b402ad5c055ab003b550076a9620d4e7e93780aa6b0154cf29098ece92f80aa5b0154af66c94dd7927803a4b00748ec5c90eb511f80ea3b01d46f5608cc04cb78099670132be02655c04ca780394701327e0264dc04c978099270210de02a19c0842f80a8570f009e00e11ea381f80e83707805e07009c04c0b80ae7e007afc00f5f401ebb003d75007ae802b5c801eb2803d640158fc03b1f40763e008c760158ea0231d005639003c650076ec00edd4055b2d923640076bc02ad74075a700ab4db1c698eb897401d2c803a5562c4a2e809340252480ea4500948202a8f40251c80da3500946202657401caa80794d00f28a01e4f403c9a81085d0070aa01613402c2280583d00b06a02b5b80563780ac6e01d8da02319c0563280ac630158c400f15401db3803b660076ca02ad54055a780ab4d0154de0229ac0453380aa63ad249e03a92c07523d5724301147e02a8ec0551b808a330132de02259c04ca780994701127e0264dc04c978099270150de02219c0842780e84701107e02a0dc0841781082701302e00f5bc01eb700ad6d0078dc02b17801db7803b6e01d6da02ad7c055af008b5b0156a602ad4801da2803a6f0074dc00e9ac01d33803a630074c402a97c0452d808a570154a603a8fc05d1d80ea3701746600e5bc01cb70039670072c402657c044ab80993f01326e0264bc04c9380386f0070dc00e19c01c3100a85f0110ae03a0fc0741b80b82f02104e02605c01eb2008c740078c800edb0045ae008b4c01d8f802ad72cb33f003d7d015af400f5d801eba803d6501d8fc03b1f40763e008c7a0118ec03b1d40763a003c650076fc00edf6ca9b2d863640076bc02ad74055ae00ab4e01169a022d31cf126804a4901d48a01290406d1e804a3901b46a0128c403ca680794500f27a01e4d402c2680584500b07a0160d4076b7d8e56e01dada02adac055b500eb690076ce02ad98075b180eb610076ae02ad5801daacf726f0154d602a99e5193180ea5f00d4ba03a96c0252c80ea5700d4aa03a94c0252880ea3f00747600e8dc0751980996f0132ce02657c03cae80995700f2aa0264fc01c9b80992f01324e0421bc0543380e85f00b0ba03a15c02c2a80e83f00706e0ec0bc0d8138098170118cc03adb4045b300ab65015adc03b1b40463300ac650078ab644d5407524d562410118cc02adb8075b6d8f35500d47a0128e40351a804a3100f27a01e4d402c1e805835015adc02319801e2a80ab6e0116cc02ad8801daa807a3d00f46a01e8c6b409e80e93901d26a05a4c40841e80e835015cfc0235d801eb280ac7e01d8fa03b1f00463b00ac750118e802b1c801e3280ab760156ea02ad96c91b200eb5e0156bb640d70075a700ab4db1c69959c9340752480ea45aaa48202a8f40251c80da3500946202653404ca280793d01327402a4d803c9ad8d13402109a03a11402c1e805835011adc00f19801db7003a4962a48201a8f40251c806a3500946201e4f403c9a80583d00b06a0235b801e37803c670118c6022d9c045b3008b650116aa022d3ec59a7008b4d0114de0229ac04533808a6375a49e00e92c01d23b1424301147e01a8f40451d804a3901146e01a8d404519804a310112de02259c04ca780394701127e01e4f40449d00893701126c01e4d403c9a00992f01324e0221bc0443381084f00708e0220fc02c1e80883700b06a0420bc08413809817011ade0235b8046b6808c6e0078d802317801db7803b6d0076be022d6c045ac808b5301d6a20229bc03536808a6b0094d202299c03532808a630094c202297c0452d808a570114a603a8fc01d1d803a3701d4660225bc03cb680896700f2ca02257c044ab80993f00726e0264bc04c9380886f0110dc0161b402c3600886700b0ca0221880442f80885701d07e00e0dc0841781082701302e00f190075be003b6c0156b8022d300763e00ec7401d6f802ad7001eb700ac6a0158cc03adb8075b680eb6573e47a03a8d404c9e809935a8c07a03a0d6c433f00ad7a015aec00f5940763f00ec7d01d8f802b1e80563b00ec7501d8e800f194075bf00eb7db0e6cb618d90055af00ab5d0156b802ad38055a6808b4cacc49a03a92407522d5424101b47a0128e406d1a804a3101329a02651403c9e807935a8a09a03a11402c1e8058350158d402b198075b700eb6d01569c02ad361191ed7e23501327a0264d6b801ed6d03500d46908d192b09be583364b046b8012d32c0124006a44af4469600d30025a0006a44 17 131071 7 127 11 2047 23 8388607
def cc_39_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002b000ad06a0998831860486008404818570236e836e016d026a06582456835405528350844e054b853a233883378237803603348333823105202200400000 0x2de926004a3cb7a6b402ed580aca500594600b25c05648801e36dbf46a0178cc00f19401db7003b6db826b5700d5805da75bf34d00947a0128e80251c804a38b7c46c0128d6de11a004a3102b2b401655802c9e80593500b26204a0f40941a803d7dbc2af402f5d801eba803c7e0078fb78d1aaf123300bc5ebc28ba012d34025a5004b4900969177cd18025a2dd83445bc4fc0129f56d13e004a6d0094d575899802532dcc2640174bc0129764492e31a24e00949a01a9300251f004a3d02d29a05a5140249680492a00924c01e496e189201586a2640cc0321340642280482d00905401209802c12dbb02400969801292003522007934b7069801a8f00251801284c00969801a8f00b51800793400b09800f5f40a6bd014d76007aea00f1f801e3e809c6a0138cc0531780a62e81ab7e00f6fa06adf003db5009b660296bc01ed740a5ae5b924d02d4936dc9140b520807a3d0094736d88d40251880794600f28801e4d804c3500986602509a04a11402c1e80583500969805a92003522004924b6669801e4f0025a6006a3c00946001e53003c9201284c007afa0535e80a6bb003d750078fc0271a803e33007c5e0076fc00edf404db5009b660296bc052d76da126804a4900f48a012906d911e816a39b6246a05a8c403cbf00796600f2bc01e53803c9f00793c00f24c0261a804c3300584d00b08a04a0f40941a807815ade8c804317002c1a010b6c00b6b0042d3002c32005854ade6b001615002c1a004b4c00949001a91002c1a015b4c00b4780128c002c2600582c00969801a8f00651800584c00b06800f5f4086bd010d76007aea00f1f801e3edaf46ab5c8cc0431780862e815b7e00b6fa056df002db55ad3660216bc016d74085ae5ac24d0194936ac91406520805a3d0094736a88d40251881294d02528a0164f403c9a80586600b08c01611002c1b00582eb4c8c801619002c26010b4c00b079698d6002c3600585400969803292003522015b4c00b078012d300351e004a3000b09801609001ebe810d7a021aec00f5d401e3f5a846a00b8cc01717801dbf003b7db4e6d5694d98085af010b5db4849a01292402d22804a41b4647a0328e6d111a80ca3100f29a0165140949e81293500b0fc01619802c2f00584e00b07c0160f002c13005816c6eadf8d159c01e37803c6dc2c8d78511a801e33e2e4660078cb65116c01e2b803b6f0076dc00edb7161add6b35ac506af860d5b0b1a7e1534ec2869b4689be73135cc526794a4c71ec96e0a12bbb024f00749600e91d8c121e0a23f74247b7f48ec0251cde8237bca46b6e88cc02518a7b16f4d62ce02655d2c0a7803947b6a27e01e4f6d809b80793547a25e88c49cef8379c606732a0b45dc15c9882b07904f00708f6a40fc02c1eda103700b06a0f40bc0e813807017 16 65535 7 127 11 2047 23 8388607
def cc_39_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8123f0df80f447a03b116b8ae34f427053429624b0258114c8a0450210ca725202711304942462230118074c0990400108042001 0x5d225400d489718492de8125da03c02b0600160b00ac25139046bb805c05608ae88aa5da13c00b259714052ef23500bc665aa4dc0129b40252e804a5abae4ac012956e812a00ba4e00949b7748f80251eddb23c00925a0124a802493007925b882480561689c02b5d903e02b0640120b40241500482600b04b6f009002c2a01584826e08801ada2bb9ac42235400947175c8d002c3201585826c0a95e08d2e911a5d224c009479748d6805dab01584ab9c08d7440b80ac115cf24400925173849001e36dd446a0178cc00f19401db7003b6dbaa6b5088d59ee1a900bb4eba869a0128f40251d004a3900947174c8d80251add023400946205a4f40b49a81585ab9a0ac0320f40641a804a38b964684d4112e311a5c624c009479718d6805dab01584a26808d7140b80ac11003c6db908d402f19801e32803b6e0076db728d6ae49ab00bb4eb9069a0128f40251d004a3900947171c8d80251adc423400946201e4f403c9a80793102b0b44cc1580641e80c8350094717088d002ca25bd234 13 8191 5 31 11 2047 23 8388607
def cc_39_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x920778347781760374837480728472016e876d826b846a036a006981698069806901690069005e955d035a853f373a893884114f0f040b080787048604800009 0x239e007738003c6c0158c001ad92ff9aa13e054007afb8195e805ebb003d750078fc00f1f704a356074660178bd8191768e1bf004b720096d5068d9805daf004b52c0a69c012d37001a6004b45009684012d04025a0003a7e0094f40229d801d39004a6abfc4cc02e97801d2d003a560094a579891802522806a4400947c0128f40b4a681694500927a89c4d40249680792502b0d44f41980642680c84500907a0560d402416805825be40797f0df005d185f104cbee8c8012d2002c1e5f934c00d4780128c2f782600583c0096d17dcd6003536004a6082c4a84f0152f701e5de230bd8098012d3005d3e50b25c009478012930034965d9120be44d801692001e36dec46abe28cc00f19402dad5f03560074dc00e9b6f792d5ee256bda49d7b09340251f005a3600b46401a4b40249480692500924204a0b409412804a3c00d258056480025a6006a3c02b4617a819002c26003d7dbeaaf57ed5d801eba803c7e0098f40231d801e395fa46a85c8cc02317801e2d003c566328a400edf801dbedf836abec6cd79cd7afa9ae804b4e00969a012d328d93f4a72728fc4d5054999d892f31d252be849cc68936fa11f006a3d00d4780128e6ef919004a31bb046001e53403ca2db713db6226a9004b51209299606a2760cd7cc13802c26deb04c00b08b7a410ad581eda203508005a078094045a8003b4c00769000ed10025a031c25000949001a91002c1e004b4c00d4780128c002c2600dd6f01bace00f1bef3a35803c67bcc8c603716c01e2b803b6f0076dc012dac025b5006b670096cc01ad8c01db1006b5b01b6b401ad5c035ab006b4f00d69c00ed2c01da5003b4700768c01ad0d671a1006a6f00d4dc0129ac03533804a6394c4c401296c06d2d006a5700d4ac01a93c03527003a4b00748e01290d8d921006a3f00d47c01a8f40c4b78189670132ae06253c01ca380693f00f27a01a4dc0349a80492f03125a01a49c0349280f86f01f0ce03616806c2b80d85601f09e00e11c0341f80683e00b07a0160f00341b80583500d0640120bc07c1680682700d04a03e05ebc12a41823cb96249708090025a45e43445a24f95dc9924312e006a4cb942497040916e93e00da6c8444a922c932e489213a054b80049778d116e13e5d42645ae4a9720492df8125de35c009698b6c9f2e993248a25cbc049801a8f2e38925be024 16 65535 7 127 11 2047 23 8388607
def cc_39_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xab00a904a881a488a303a085863582876cac4bc232333200318130032d852c032a0429022685248410a80f030e810b860b8009050881080108000781000f0000 0x252c61e25484048852411002ca2004b68c3e6c907cd5003536422254c3a2485201530e012005c5c00b0c8016112d3236003b6c0156c001617002c22003d6f007add89d1bac222f003b6f0156d602ada801db380ab660156b6022d66c31a4d1d26f0154d602a99e54131e2625f00d4bb89096c0252ce2125700d4ab86c94c02528c1e24576647e00e8ec01d1bb1f2330132de02659c04caf80795d0132ae01e55404ca280993f00726e0264bc04c9381086f0150cf86817c02c2ee1905700b0aa5e0114a382207a03f00706e1040bc0f8138098175ae8a000ed3001da4003b4400968002e8e00351a003d7e007afa00f5f001ebb003d75007ae802b5a801eb3003c760078ea00f1d00463500ac660076fc00edf401dbe00ab6a0156ccec897401d2c803a5563c4a202293402524e17245009482e888f405d1cde723501746205257401caa80794d00f28a0524f40a49a80a86a0150cc04217401c2a80584d00b08a0420f40841a808d6f011ace00f1bc01e37003c6d0078ce00f19401e31808c620078b602b16801e2b803c560076ce00ed9801db2808b5b0116b4022d5c055ab003b4f00769c022d3404537808a6b0114ce02298c0552d80aa5700749e00e92c01d23803a4301147e01a8f40451d804a3901146e01a8d404519804a310112de02259c04cab80394f00728e0224fc03c9e80893700f26a02e4bc0a49380886f0110ce02a1680542b80a85600709e00e11c0441f80583d01106e0160d405c1781082702102e0235bc046b3803c670078cc00f1940462d808c570076de00edb801db680ab5b0156b402ad5c055ab003b4700768c0229bc04535808a670114c602a96c0552b808a4f01149602291c04521e0d23fc0c4777d48def091980896f0112ce02655c044a780894702927e0524dc0a4978149270110de02219c0542d00a8570150ac02213c0442381083f02106e0420bc084138108170076d984d1f3091be00bb6cb068c93d9170025a4004a3800d468013150a302a005844c1e6d908cd62869a61450540176f8012d50025b4583358c0847001a8d0a202a00bb7cc0649001a9128591a003d7dc1aaf58455d801eba803c7e0078fb8411ab072333a245ec1a8ba02edf805dbe80bb7c85e6d5830d9a871af60b35da146b8012d38025a6804b4cc0a494012927001245f424600d48a01a91002520df4236bcc46b6e4536d90a280793d00f26a6601a8a18335ac04db4608a0160f402c1ac1c34c009680036910a102260836c0096c106cd50035325ff2542820a802edf2861ae004b4c00d4897808d0a0022602234c0449802edb805db6c1c35ac086ac02ed3b019a6e0123600946b76c8d003c9e80793502b0b44fc15802c1e805835 16 65535 7 127 11 2047 23 8388607
def cc_39_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x962846a8e1246f4a97250340a5519e9527490322644f0466e1437001b604db005c231ede8ec145444290213c18961027480d8c0543028040f0a070103408042c02000002 0xdade01b5b4026b5804d6900dace023594036b1804d6100d8de01b1b40363380bc650158be02315c01db7803b6d0076d600eda401db3803b650076c600ed8401daf803b5b0076ae00ed4c01da5803b470074ce00e99801d32806a5f00d4bc01296c0452d006a5700d4ac01294c05d29004a4b01749401a91c03523003a3f00747c00e8ec01d1d003a3700746c00e8cc01d1900696f00d2da01a59c03cb281495f0112ae02651c01c9f80393700925e02e4b40349380692500d0de0161b40343380586501f0be02215c06c2500d84701b08c00e0fc01c1b80482f01705a01a09c0341280f81700d8be02f16c0462b806c5300d6be02ed5c055a7808b470074be00e96c01d2b803a5300749e00e92c01d23803a4300747600e8dc034af80b95702929e02251c04c9b80392f00724e01a17c05c2b81084f01108e6740e80841b95303600705e00e09c0d40b80ac5f0118ae00ed7c01dad803b570076a600ed2c01da3804a5f0094b601295c02529804a4b00948e00e8fc01d1d803a3700746605257c044ab80994700727e00e4dc024978049270190be02215cce02500c8472a408c00e0fc01c1b80482f00904e03205c03e2f807c5700f8a601ed7c03dab80ab4f01168e00e97c01d2b803a5300749e00e92c01d23803a4300747600e8dc03caf80795b00f2ae01e54e910a780894b01128e02e50c05c9dc4013700725e00e4ac01c9380392300f0be01e15c084278088473360740420dca881b00382f00704e02e07c0940b808c5f0118ae02b14c02daf003a5f0074ae00e94c01d27803a4b00748604257c05cad8109570172a602a53c044a580894701528600e4bc01c9580392700724602617c0842f0098570130a402613c0442380382f00704e02607c04c0b805c5f00b8ae01714c02daf805b5d00b6af8e8d54055a7808b470074be00e95c01d29803a4f00749600e91c01d21803a3b00746e01657c02cad80595700b2a748453c044a580894701728602e4ee1f89b80392f00725600e49c01c9180585f00b0ae04a13c0442380983700705e00e09c05c0f812817007ade00f5bb0aab6803c6f0078dd9111b71fa36003c670078ca00f1880562f808c570076de00edb801db6803b5f0076bc00ed6c01dac803b53c5c6a400ed4401da5d9734a00768e00ed1801d37803a6ec7c4db8f49b001d35803a690074ce00e99401d31803a620094c38f09829012f808a5b0114ae02e94c05d25c3e24700747e00e8ec01d1b803a330072de00e5b803cb6e3b16c0072ce00e59401cb101495f0112ae02651c01c9f80393701725e8b049c01c3780386e00b0db8e41b001c338038650070c404217c0442b99904a02108e54011801c1f80383701705e05609c0d40b808d76011acc00f1f40463d008c760078ea00f1b40563500ac690158d002b19801e32803c64b2c8b200edf801dbe803b6e0076da00edb3159aae2735401169c022d361e936804a690154ca01298406d1e804a3901b46a0128c403cb680796500f27a01e4d402c3680586500b07a0160d4035be004b7801d6e801adc00251c006a340076ba022d68045ab003b5500f4dc01e99803d31003a5e0074ba0228f80451e80d92d0092520364940249080582d00b04a0235f8046b7003c7d0118f200f1d401e36808c6a0118cc00f194045bf00eb7d01d6f800edb801db6808b4e01169b8d89f40253c808a750094e20368f40251c80da350094620225f803cbee3517c00f2ea0225c803c9e80793500b0fa0161d402c1e805835007adc00f5b401eb2803d620076cc00ed9401daf003b5d01569402ad1b0991e80ba39bf846a02e8c40a49e81493501509402a1180841e810835c640a800f17c01e2d803c570078a602ad7c055ab808b4f01168f8c497c05d2de302570174a602293c04525808a4701148602a8ec0551b81495f0292ae02253c044a380993701725e05249c0842f81085701109e02211c0541d00a83701506c02e0bc08413810817007ade00f5b8046b6803c6f0078dc00f19c01e31008c5f0118ae00edbc01db763336dc5e6d800ed7c01daf003b5d01569602ad28055a380ab460074de00e9b801d35803a670074c600e9880452f808a5b0114ae02294c0552580aa47c2247e02e8eefd91b80ba330072de00e5b801cb38039620112be02255c04ca381493f02926e02e4bc0a49380386f0070dc00e19c01c3100885f0110ae02a1280542380a84602107e0420dc05c1781082702102f5f9190025a4006a4cbc84800160f001ebe80ad7a015aec00f5d401e3f003c7dc548cb6111900562f00ac5d0158b803adf8075be80eb7cc546ca02ad78055ae80ab5cc2049b824926fc122de324185e47a0128e71691a804a3101329a02651403c9e807935b5e09b69c11402c1e8058350158d0022d300562e00eb7c0156b8012da30411c006a3429e0a800f9fb15abf62a56e0078fa02b1e80563b003c750118d365516401dbf003b7dc546b3610d60055a700ab4d0156998a49b402534c2e2650094c30a49570711ee07239bec46b7888c403cb68079650132aa0264f404c9a80586d00b0ca5e4154a702a5ae03db4a06a022da8045b300ab5a0156b202ad58045a4c2825d0154aa01e57403caa80585d00b0aa0135b211a2e62526800d4c9084910a6822620254c4a6d8012d80035325ff2542980a852c0d002dae00ae78007ce00135b2fba36003b6c0156c001a9730f92862316cc440d85281131012e61e124 17 131071 7 127 11 2047 23 8388607
def cc_39_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa8e768db8957be8cdf00eec1b65239f27ce42e10c6c091404092dac38be1a050c0281c8c0a0a040301028040b83019160b0b046e31b3089f74401f1d4588eb8293c0029 0x3d2f807a5b00f4ae01e94f2c127808a4b01148f8d490c03caf80795b00f2ae01e54e978a780894b01128e05a50ddc09781692b6ba24e05a48c03c2f80785702109e02211c0941781282702503e04a05f42a3768545ed086de00edb4045b5d8a3690116ce00ed97419b1e72361cae6be022d6c045abe34353cd64df9a09b404535804a690114cf19c99732131804a61a5c4be02296c0452bcab25376e47edd08edae11bb252330132df97c5b803cb6e5e16c0112ce01e59404cb100995f0112ae0264fc04c9b80992f01324e0421bc02c3680886700b0ca04217c0442b87c03f0ce06e10c0bc10813809817015cfc00f9f401eb500ad69b1cad00231d801e336564640118ac022de801dbc803b760076e200ed9801db280ab5a0076b202ad6001dab003b550076a800ed4401da4d2b27d0154ea00e9b40253480da650074c31449740252c80aa550094a20265f404cba80396d00f2ca01e57403caa80386d00b0ca01617402c2a808d6e0116d400ed9801da4806a4d00949201a9140252080794d00f28a01613402c2280796c00daf800f5e32d2ba003d700094b001a95003e37007c660078c402317801e2e808a5a0074b200e95801d28803a4600748a00e534024a480d94500728200e13402c22808d7e007afb96d5f0046b7003d6d0118fc0231b801dbc803b750076e2022da801db4803b660076c200ed5801daae5927d0094f20229d402538d2a26d0114ca00e9740252c80da550074a20225f803cbee5817c00f2ea0225c804cb68089650072ba01e55402c3e8058750070ba016154045ad003b5601569400ed1801da280ed6bb1cad200f1bb2b22f003b670076ca00ed6c055ad003b570076ac00ed4c01da280ea6f00d4da02e9ac0253480ea6700d4ca02e98c02530d2725f0154b602a95c05d29803a3f00747600e8dc01d1980996f00f2da02659c03cb280995f0132ae00e4fc01c9b80992f01324e03a1bc02c3680e86700b0ca04217c0542b80383f00706e02e0bc0ac1380981700dade01b5b8026b5804d6a00dace013598036b180bd6201b8de03719c0362f80bc5d00d8ae01b15401db7803b6b0076ce00ed8c01daf803b5d0076b600ed6401dab803b550076a600ed4401da5803b4700d4de01a9b802535806a670094c602e98801d2f803a5e0074ba01292c05d25006a4700d48c00e8fc01d1d803a3a00746e00e8d801d1981896f0312ce01a57c03cae80695700d2aa02651c01c9f80393700925e01a49c07c3780f86700d0be0161740342b80585501b09403611c06c2300383f00706e0120bc0341380f817007adf9255b801eb6e5c46fcae8ce00f17c01e2e803c57caa8aa00edaf291b5003b690076ce00ed9801db1803b610076ae00ed5801daa803b4b00768f4989bc05d35cc62670174c600e97c01d2e803a5b0094b200e95f2a12a803a530074a202e92e26123803a3f00747600e8dc01d19a7c16f4d82ce00e57c01cae80395700f2aa02651c01c9f80393701725e8cc49cf00379c70670070be00e17401c2b8058553420945e811cad02300383f00706e02e0bc0ac1381a817007ade0235b801eb6808c6f0118ce00f17c01e2e803c570158aa00ed9c01db3003b650076ae00ed58045aae2f354011696022d1c04537808a6b0114ce02298c01d2f803a5b0074ae00e94c0552580aa4701147e0228ec0451b808a330112de02259c01caf80395701328e0224fc0449b80b92f02924e0221bc0443380385f0070ae02a1280542380a84601107e0220dc05c1781082702102e00f59c01eb3008c660118bc00edbc01db380ab630156b7638d66c91a480aa6f0114d602299c0553180aa5f00d4ba02a96c0252c80aa5700d4aa02a94c02528bb623f00747600e8dd9211980996f0112ce02657c03cae80995700f2aa0264fc01c9b80992f01324e02a1bc0443380a85f00b0ba02a15c02c2a81083f00706e0420bc08413809817b1e8c803adf2c79ac159054007adc02b1bac7a2f003b6600769201a9740252c806a550094a311891403cae80795501328a01617402c2a8108452b008806adf003ca200793c02b6f801611002c1e00ad6f011ace00f1bc01e36803c6b0118d400f19c01e33003c650078b600f15c01db7803b6e0076db940d6ec71ad64f357c9c6ac00ed3c01da7008b4d9324de0229ac0453380ba630174b711495c01d27803a4b00748e00e90d8d11f806a3d0174760128e6f311b806a350174660128c40a4b78089670132ae00e53c01ca3e4d13f00f27b9304dc03c9a80b92f46224e0421bc044339a005a0210ae55c15801c27803847c9607e0160f72501b80583501705e05609c0d40b808d7e007afa00f5d4046b900ad6a015acc00f1d801e3a808c6a0158cc02f1780462e804b7a0116ec02ed78025a9008b4e00969a022d30025a2804b42009682012d000453f003a7a0074ec0129c80253500aa660174bc00e96801d2b004a5201148c01291403522004a3e00947a0225340a4a280492d00f24a02a1a80543300884d01908a0120b402c12808d7e007afa00f5d4046b900ad6a015acc0231f801e3d003c760098e402b1a8056333a245e0078b400f15990a29003b760076ea022da8055b361735e0116ba012d38025a6804b4c0114f40229d9da92f32325201149c0229340451f006a3d00d4780128e404519004a3101146001e53403ca280893d02926a02a1a80543300584d00b08a0220f40841a80ad6f011ace00f1bc04635803c67c2e8c603716c01e2b806b6f0096dc01adac01db5003b670076cc012d8c025b1006b5b01b6b401ad5c035ab006b4f00d69c00ed2c01da5003b4700768c01ad0d6b1a1006a6f0094d60229a803533806a660094c601296c0352b806a4f00d49c00e92c01d23804a4364448401a8fc0351f006a3d0292de02259c04cab81894f00728e01a4fc03c9e80693700d26a0124bc0349380f86f0110ce03616806c2b80d85601f09e00e11c0341f80583d00d06e0160d40241780682701f02e02b5bc046b3803c6fca48dc00f1b401e33803c65c2c8c785118acca2dd9845a0078af4d915801db3803b660076ca022d6ec51ad00ab57ca26ad858d3f249a761434da4a4de0229ac04533ca92638fe4b711095dda127803a4b00748ec8090c0451fba423dc904760128e72391be462350114660128c40a4b78089670132ae96453c01ca380893f00f27a0524dc03c9aa4112f45e24e0421bc0443399f05a0210ae5581583d82780384701107e0160f40841b80583508405e08009c0400b808d6b011ad402b1b804633003c560076de00edac01db1803b5f0076ba00ed2401da280aa6f0114d602299c0553180aa5f00d4ba02a96c0252c80aa5700d4aa02a94c0252880ba4988248a00e8fc01d1d803a370074660265bc044b380995f00f2ba02655c03caa80994500727e00e4dc04c978099270150de02219c0542f80a85e00b0ba0161700542b8058550150a46781200842295404400707e00e0dc05c1781082701302e02b1b804635008c660158c40131780262e803b4d00769200ed1401da0808a6a0114cc02a9680252c80aa560094a202a91805522803a3e00746401e53403ca280b92d03f24a02a1780842ee4205c0150aa02a14802c2680584501768c022568044ab00b94a02128c02a4d80549a80392e00724402e0740fc0a808c5b0118ae02b14c055af805b5b0116ae016d4c01d2f803a5b0074ae00e94c01d27803a4700748600e8fc01d1d803a3700746602a57c044ad8089570152a602a53f210a680a94b01528e02a514054a180593f0172760424dc02c9980392f00725600e49c01c9180a85f0110ae02a13c0542380583f02106e00e0bc01c1380b81f03f02e02316c0462b80ac530076be00ed6c01da9803b4f00768e00ed0c0552f808a5b0114ae02a94c0552780aa4b01548e02a90c01d1f803a3b00746e00e8cc054af80895701529e02a51c01c9f80393701725e05649c05427008c5b0118ae02b14c01daf803b5b0076ae00ed4c01da7803b4700768748c97c0452d808a570174a790c93c0552580aa4701748600e8fc01d1d803a3700746605257c044ab81f94f01528e00e4fc01c9b80b92f45c24e04217c0442b81084fc8209c02a11f2002100383f00706e02e0bc0ac1381a817 17 131071 7 127 11 2047 23 8388607
def cc_39_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb017602dc45b80b6056c02d805a82b5016222c0157c196e52426364c6c08d811a061c639e77380d44d478a6894d009220d739652232644086490032 0x1e2c008c50009698ccc9400351e67a230cfc2999f41333d91e6781240094719e08d0025a467a3445d84f99e49933312e006a4ccee2499d8090085ae00584400b079a095b801e37808c6b0118d400f19c04633003b6f0076dc022d3c045a7008b4da604de0229ac04533cac26377a49e00e92dbd924803a4766a486cc89074091f806a3dcfe4760128e73e11b806a35cea4660128c404cb780896701329e00e51c04c9f80793d01326e01e4d404c978099270210de02219c3e827803847ce807e0160f73981b80583508805e08809c04c0b806e7c007cf19b59d001f3866f3780076e80129a003532331230cdc8f000f1d001dbe004b7801d6e801adc198120004a3800d46801e5b337a3e66e470cda6f8022de001dba004b700096d8022d92831aa66117c0132e001e4d00273f004e7d009cf80135a40463f008c5ece26fa022de4045bae703710076db9b0da401db280db610114f40129e40453c008a7600d4ea01a9d002538808a660114ca0229680452b00da3e65e4640225f804cbee6017c0112ea0225c804cb800796d00f2ca0421f40443a80586d00b0ca012db8045b5008b660096c401ad38035a6806a4d00d48a01a8f401d1c806a3500746201e4f404c9d66a13600f26a01e4d002c1e805835009ad60135a4035b7803b6d00d6d79a4da4035b3803b6500d6c601ad872c9af808b5b0116af8d8d4c03533806a6600d4ca01296c0452d006a5700d4ac01294c0351f806a3e00947601a8dc02519b2e23200d2de01a5b4034b38079650132be02255c04c9f80993700925e01a49c0343780586d00d0ce01619407c2f80885701f07e03e0dc0241780682701302e012d40025a400db44ccc4b800e95003526003a4801b48801290005e3e6664700176f8022de001dba006b7002d2f80265c0046bf008d6e0178fa0231e40463ae674710096fa012de8025bc804b780116ec012dd4045ba004b6a0116cceecd38025a1008a7e0094fa01a9f00453766524e00749400e91802521004a3e00947a0225f804cbe81697c0112ea0225c804cb800492d00f24a0321f40443a80482d00b04a01f5b804eb3003d620118b20529a801d33003a560074aa02292801d2300395d0092b203655401ca880392965424200e17402c2a808c5e0296d4052d98045ad008b560074dc02699803d31003a5e01147c0228f5bb89cb2913101b25a0124a406c9280492100b05a01609403d36014a64009adc02759803eb1004c590074bb98496401d2a80da510292d4036598044ab00895501129402251806c9732812200b0ba016154045b7008b4e0114df98c9b404535808a690114ce02299404531e6226100f4be05296c0a52b807a5301149e02292c04523808a430112df9805b4044b58089690112ce022594044b181696100f2be05256c0a4ab80795301129e02252c044a380894377225edd44adaf093b261230110de0421b40443380886500f0be04215c0442780884702105e04209c0840f810817 15 32767 6 63 11 2047 23 8388607
def cc_39_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x87c085897c26706f6f4465e665c0630b610860c15e4a5e405c4852684d5440f23ec83cc832e825f418b50ee704e802c801c401810006 0x2b59b4ca2a80ab6a0076cc00ed9401dac80ab4a0154d202e984056bf003d7dd30af802b5b801eb6d8e56c0158ec02b19801e2b6564540156f400edd8055b5003b690156d000ed9801db2803b640076c200ed5801daa803b49d224da02a9a40553280ba610074ba01296406d2a803a510132da02659401cae8079550210da02a19401c2e8058550078de02b1b801e3380ac630158c400ed9c01db300ab4fb1c69c02ad340553780aa6b0154ce02a98de1127803a4b00748ecf890c0551f806a3d0154760128e40551b806a350154660128c404cb780996701329e00e51c04c9f80793d01326e01e4d404c978099270150de02a19c0842780384701507e0160f40541b80583502105e04209c04c0b80ac680158c803adf0055a600ad76015acc02b1e80563b003c6d0158d402b1a40563400ac660078ca02b192c422c80ab7e01d6fa03adf001db7003b6d0076d9a54d57139aa00ab4e01569ba3c9b40553480aa65d124c20368f40251c80da350094620265b404cb280793d00f26a0421b40543280583d00b06a02b59b49a2a80ab69d206c367cd640553500aa6600d4ca02a92806d1f33d23200dad800f5a15f2b2003d60d1c6d000ed900252c006a540076a9a419f2c1234003c640076d8012da0075b2006b608506a80128e00351a68e46cb048c16791615f1b600ab680076c8012d82791ac00ad7e01bafba495f0026b7004d6d009ad802b1d80563300dc56a5a8a9a44db4055b480ab65d1e6c200ed77469ac803b5501b6a3674d240553d00aa760154d40129a40553400aa6600d4ca01a9900253080aa560154aa0368f99e11900996d0132ca01e57403caa81086d0150ca01617402c2a80ac6a0158cc02adb8025b5004b660156c401ad38035a6806a6e0154c401a93403522806a3d00747201a8d401d1880793d00f26a0160f402c1a804d6b009ad402adbc055b580ab670156c601ad7c01dae806b5b00d6b201ad5c01daa806b53d166a201a9bc03537004a6b0094c602a9880352f806a5e00d4ba01a8fc0251d806a370094660265bc04cb380695f00f2ba01a55c034aa80993f01326e0124bc0349380a86f0150ce01a17c0342f00585d00b0b801a15c02c2a80685201f07e03e0dc0241780682701302e012d2006da257625c0074a801a93001d2400da4400948002f1b2bb23059c4580176d802ada001db2006b609086b002b5d8056b300bc6d0158d202b19744a30d9b4590096f402add8025b6804b6a0096d2012da0055b3004b650156c8f00d38025a100aa7e0094fa0369f005537004a6d00d4d80129564b92a68824e00749400e91802521004a3e00947a0265b404cb280492d00f24a0321b40543280482d00b04ba1519b42a2b65c36f0156d602ad9f1b9b1e9735f0076ba02ad6f4b1ac80ab570076aba50d4eb59a8d9a349a664de02a9ac05533cad263d184bf1bc9740552d804a590154afa2895743929804a5177e47ee008edb291bb392330132de02659c04caf80795d0132ae01e55404c9f80993701325e02649c0843780a8670210be0161740542b8058550fc07e1a40dc2281782302701302e022dbc045b5808b690116ce022d8f411b0808b5f0116b6022d5c045a980ab4f01569602ad1c055a1808a6f0114d602299c04531808a5f0114b602295c0452980aa4f01549602a91c05521bbe23f6fe476d908dd9c11980896f0112dc02259c044b100895f0112ae02653c04ca380993f01326e0264bc04c9380886f0110ce02217c0442b80a84f01508e0420fc0841b81082f02104e02605c0473f003e7db16cf80235a40463f008c5e0116f400ede4045bc003b760076ea00edd001db8803b660076ca022d6801dab67127d0114f20229d405d38803a6d0094d203699401d30803a3966e4620225f804cbee6317c0112ea0225c804cb800396d00f2ca0421f40443a80386d00b0ca0235fb412be008d6e0078fa0231e80463c808c780118ec00f1d40463a008c6a0118cc00edf801dbe803b7c0076dc022d38045a6e7027d0114f20229d733938b7e24966c4820368f40251c80da350094620225f804cbee6217c0112ea0225c804cb800793d00f26a0421f40443a80583d00b06a0231a80463300ac5a0158ac022d38045a6b7d2496684839b8d70025a668024800d4899ec8d0025a868034c00968000e96002528006a44 16 65535 6 63 11 2047 23 8388607
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_52 (Nat.sub p 1664)) (cc_39_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_39_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_39_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_39_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_39_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_39_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_39_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_39_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_39_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_39_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_39_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_39_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_39_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_39_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_39_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_39_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_39_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_39_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_39_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_39_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_39_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_39_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_39_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_39_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_39_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_39_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_39_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_39_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_39_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_39_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_39_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_39_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_39_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_39_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_39_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_39_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_39_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_39_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_39_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_39_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_39_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_39_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_39_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_39_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_39_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xd331574c57cd0ed7f43b59d2ad5743b53d2715746d7cd1adb74867cd1ad874746cd1ad6743a5fd16d4743a55d111874424ed0e94c00c5fcbd17b2f36fcbcd8f39d6ece68ff4034cce68ef3e94ccfa13339a37cf68f33b344cec9933c234cec4933b024ce68cf3983fce60df2f361cd8df736371cdb1f336c70cdadf336369cbc9bf35136cd2da72f26dccb1c733470cca93b2f263cc09b730261cc29673016dcbc5bb2f16c00315f2a46fcb15f32d574cb09f72c17cca919f2b45eca91572a255002d7f2346ec8cd5b2535bc94d5f25356c944ff25137c940ff25037c8cd3b2323bc8c8df23235002d6f1cc6dc8093f2114dc8013b20042c731b31ca6dc729b31ca60c725b31d355c721b000b57b435bf1aa7dc6a5f2d0d67c5edb719054c6097f18257c5edb2d0c66c5a8d6d0b5bc535fb14b59c529b6d0b57c331bb0ca5fc4adb30ca5bc445b31106cc3295f1025cc38d930f254c384930e024c3294f0c85fc3215ed0b56c2e916d0b4fb42d3ad0b4dc251f30937cc175db05c6ac1edb305c66c1717705b66c16d76d0a3fbfd1ab0436cbfd19aff45dbfcd3b00b56c02d370124cc028daff34cbfed52ff266b428eefe37cbd35daf4c6abf2d32f4b6abeed62f4b66bd2d76f4a3ebd213af926cbd919af6356bd896af6256bd893af624dbd2132f5064bd210ad0a37bcd1aef3463b428d6f2344b771aaddc66b77176f024cb76d1aecc6abb28faee02ebb28f2ed13cbb20faddb44bae8d2dda66b9ad6ae6b4db9a8dae8b5aba20bae6a34b9c912e7124b9a15adda64b968d2e235ab88d5ae234db888dae2b5ab8a0bae2234b76492e1234b78d6ade356b78d36de236b7ad6ade234b76092d0a33b6c936dc34cb6c916db235b424fed8a4db66d32d8a3db628d6d0937b551aad5466b54d9ad524db54916d5235b420fed146ab44daad3358b44d9ad124db448f6d1235b420dc00b53b3d5f2cf458b3697ece25cb3694e9fd6ea7f1ae9fc6aa7f19acae7eb2ad969fc63a7edbac6b64b22d56c6b5cb1ed56c6b4cb1a4d29fb6bb16d3a9fb6aa7ed9ac367eb0cd96c3364a7ed8eb6355b04d92c135cad88fec034cad88eebe364afa952be04cad88debd23cae4d12bc234ae4992b925caea8d2b9124ae68d2b9024ad88ceb7c64aded92b603fadad92b6037a7ed8aae67eab95eab4134ab91eaae472ac35f2b0c78ac31a2b0b78ac2dc2ae37eabb5baaec62abad56ae35ca7e8fead362a7e8d6a4e7ea935eaab45ca931eaa4c72aa15f2a8478aa0de2a8370a929faa556ea951aaa6138a94daaa5362a924929fa33a819faa3364a811caa157ca86d52a1370a80dfaa024da7e0fc00b4ba6b5aa9c24fa761729c247a7013e9c047a6b58a9ab6aa6a97400b479d31be99349a5f5f297b71a5e5f274c67a5b17a74c55a4f1f693c75a4f19694574a4f15674b6f9d2dae90d7da431f29097ca421f274b67a375968f568a36d5a8da3aa368da74b63a311fa8c4729d2d6e80d6fa271c289b70a265f280d67a2115688355a031ba80c63a16d5a85a3aa168da80c62a124d280b5ba02d5e83466a02d5a8093fa024de8083fa020de74b599fed8a74b579df5fa77c699f55ba7d3559df1a27c3689dedfa7b4689dedca7a3649deda67856e9e0d56781369deda274b4b9d55ca755689d758a753689d2d1c00a5f9ce91a6a4639ca93a6a45b9c0d6e70a619c2926702569a8dba6a2669bad266a2569b0d6a6cb5a9b296a6c26e9a893a6ab539aad2e6a12400296e57c6d95edbe57b63992d6e64b57992d5a6493f9924de6483f9920de57b6198f5f257b5f95ed4e5fd7c97f1c66136497edc66035597edc257b4b97b5c257b4797698657a5e9709b65c26195e1ba5935596493e592439648ee5923795e1b25836195e18800a579035be5647190359e552449031ae5346694cd1a5334490318e5067e9411fa50472942d725024e90316e4db6193896e4e2539369b240b66932d8e40a6e9211ba4b354920d8e4835b920d4e48d6e9220da4835190295a4156f91b1c241567914d5a4523690518a4356e90cdba4336290516a41d6e906d364135a90293800a538e51ae3e3468f893a3e2468e518e3d3618e4d9a3b3638ef18a3b3598e49ba3a3618e499a3924e00292e383597895ba36c6c8dad25e256b8d6d25e256a8d0d863436078959a3334978958e2a34f8c71722a34b8a8d262f5688bc5722f05c8a8d1e2e34c8af1522d3448ae4d22c3448ae0d22a3438a813e2a04778958a2935889b5fa2834889b5ca26d6989b5a1e236f88b9c62535688b9c222b6e88adb22335488ad39e236b87f5c61fd7087f1f21f97c87e1f1e236782b9fa1e57c82b9e61d35582b9e20ae7282b9c61ac5a86b15a0ae7082adba0ab6d82adb21835c82ada60ab6585ad720ab618555c21535082ad560fc6e83f1a61334883f18a0fc6183f17a0fc5283e97a1012483e94a0ab548379c20db68836d520aa3a82d9c20c23c82c9820b25482a8d9e2363826d220467a822d220467281b5e206d7081b1920447e8139e204e70812d5204372788d7dfde7a7f79c9fdc7e8039e200e70803151fdc727fd5e1ff5707f6df9fe36c7f6dc9e23537f2d55e8c6e7a31adfb4647a318df94557e4929f92467a3189f84707a2dbdf6b697dad85e8b6e7d51f1f535c7a2dadf2d7c7cb181f297c7ca1f1e8b677c6db1efc747bed71ef9347be0d1e8b637a8db5ea3557b6d51ea34d7a88e9ec24c7a84d9ea03a7aa931ea0367a2d89e883f7a20dde235178ed4de6a5179a925e3a5e794d49e525278e8f9e424378e491e226a78a985e226600291de0469780db9e02627075bddc56e7711c5dc37e7709c9dd27c7705f9dc17c70759ddab6676a8d9c1c6b762d99d8b5d7628d9c1c637599f9d657a758de9d637270716dd346f7525f1d346774f179d3455706db9c1b6a706d99d146b706d89cc46b73ed91cc463738da5ce361730db9ccc62732db9cc34e706d69c1b56728dadca3637069b9c7d6f71f59dc846e71e959c1a62706969c6246709589c4e707129b1c236b70b9c1c2a6c70a951c236370695800a3f7029b9b456f6eb5b9bac726f95b9be2466eb1c1baa7e6f3179baa7c6ecdc1bb17c6ea5f9b45676dd1bdb74676dd17db74576df179b74556d09b9b42666d7159b4d6e6d31b9b42560028edb34626815bdaed6e6bb1c9b0d6e6c24f9aec706bedc1ae97e6ba5f1a05676811a9a756f6b25f1a756769cd6dab16c69cd5da9c6e6a6579a735669c4fda713769c0fda7037681189a556e696d55a5362681169a345f68f179a3457680531a0c5f687179a0c57682d19a004c0028dd9d46967b5f19d36e6775f19d26e4fd5bd9356e64d1f99347264d1c599d6e666d1993470660df19837064cdf99337c64c9f99616e64c9f193b7c64edc193a7c64e5f19317e4fd59d90c66642d1990b446429193f46b6331998cc5d632d198e46a632d118ca4e6329193f4636279f989d7a62b17189c7a6271c93f45b60d1bd87d7c61edc18346761b1798345560cdad8336360cd6d8334b60e925832564fcdb97b56e6071b17b56b602d217b5635fcd297f3465ed5897de705f6db17b36b5ef9c17bb6c5eed517b3634fcd596846f5e6d656846d5e35f1684675d75b975d6d5d71b975b615d65b9684655d15f1744745a117d7346c5a115d71c5e5c65b9684555a0dad703565a0da5683635b6d596db4d5b68d9683615b31c16835b5af189683595aa8d1683535a35f168b785a2dc16834b4fc9b966b6159ad453f2665971915056f5931595056e58d9f16346c5415ad6247c54159d6146c5819d16034854158d5b46e56d1b55b34a56cd255d23856c5195b04a56e8e15b04654158955c5e5571655946c55714955c51556db955b62556d8555a6e5565b950466552db15036b54cd8153354540d8d50d6e54358950c6a542da9503494fc9593f24e53ad653fc5f52d1794b36152c5894bc5e52e0694b1604ff15d4a3564fed6d4735651cd354723651ed69472344fed4d4456e5111a945138510da9443624fed2d4045b50a8e14045350096d40a5c502911402534fe9193f1240028cd3936f4e4d8d393594f2d653926f4e49553ac694eadf93923f4e71c93923700257d37a3f4de8dd2db614db5f12db5f4b6d4d34b6f4d2d8d2da6d4ce9393157c4c4dc531c704c6dc1313594b697d2fc714bedb92da3f4b91c12e4624b68dc0095749d1ad2746349cdb9273664a91a52a37e49c9bd2947149c99d2857a49c93d272350024fd21c6a4948fd2523748718923c7248f1a121a6f48b1c121a674869340093746d1ad1f34647c9391f24646d18d1d3634771891d35946c9b91c36146c9991b24e0024bd1a3683c71bd19348461179183483c71ad16d7c45adc0f1c67448d2912348452991123424489291325444a8c1122463c718d1124e3c6da908c6f42318d08a4f4391b90e4624229390cb5c4329f108a4b42291d0b24c424d510927c4269110926442290cf1b6241e954f246e41b170f246b3c918d04b4a412d18f246240f1c0f226f408da5023613c89b8ffb7c3fe971002543fe8f0f226b3f95f0fe4603c899cfd26c3ecdd0fc2643ec990fb25c3c898cf2a6e3ca9b4f926c3ca954f784a3de118f2a543ca938f62543ca934f52543ca8f4f42543ca0a8f31543ca098f22623c6d08009273a3154e8b6f3a2d8ce8b593a2d2ce8b473b6d64e8a6f3a2954ec3513a291ceb5653a28fce95653a51c8e945a3a28dc0085f3471b4e535b394d5ce53563948fce5237346d84e457c346d7cd1b533815f0e0471386d90e0371382d54e0370346d2cdf570346d1cde3633469b4dc3713731c0dc35934697cdb34935d5c0d9b6c366d50d737135f1c0d7b7c35edc0d735134691cd657d3468fcd257d352d58d2470349188d2d7c34adc0d245a3468dc00857300d7cd034e300d6ccd46c3349b0cd2603345b0cd06c300d5ccb23f32e130cb237300d4cc9363327188c935930097cc812430096cc6b6131a1b0c025730094cc023f3129b8c023b30b188c294c30a130c0237302db8c0a6e302490c0233002128bf3492c55a8be3492c5588b136f2f0d54bc3542c4d8cb13512eada4b126f2c4974b936c2e2d8cb12452db9e8b74582db9c8b123f2d7160b1e7a2d1160b43582c79c8b26782c99c0b23542c71c8b123700211cb02452be8e44045b2b88e4ae03410114c4025f2b0914ac2442ae8f84025b2a3180a8b6c2a25b0a89602a21b04025729e5749924529053ca414b296170a4147292050a4143264910a325c288d50a22542644bca125c27cd50a024427c8f09f1542644ac9e25426449c99b542724b099a3426e490999542689109a1242660509912310094c9803410093c4024324e9bc9624424e98c9436e2529109436224e9644015f2465109193e2460504015b23d1808fa4523e9108f26110055c8e354228d8c8c25323092c8c2432285108b24422ad888a13e10054c4014f2204f88801410050c8723919716c8623919714c8435e21297084239196d6c82b5e20a8e465b532068e465b4320316465a5f1fb5847ea5e1fa8f865a5b1f31847cc601f2d8065a571e15a4785611e09787825d1e0970782551e04a87812619694c75d6a1d6db8765681d698865a4f1c5588714511c4db8735601c4d887126e1c69707126219690c7035e1968fc65a331aa90c6d9411b64e46a94e1b09086c1421aa4b86b1331aa0506595a1a6544659561964f86624319e9086612e19a4cc660141964c8401351715ac6434817158c5c36b18a9505c363170d4c5c26e1825105c162172d6c5f238172d4c5ca5b1765705ca531728cc5c1441004bc5a96e16a5104012b166d2052d6b160d205824814b58c5456915158454245152d6454b511521385424414ad8852b5014a0f040127102dac51354102d8c40a6e13516c4f23813514c4d25b1369704d2531029104b26912e9104b2611025b846c5f11b16c46c57120d304823811b14c46a5b11a94c4094410496c4524410494c41b4b10e4a041b4310652c4214c10650c411341020504012300211835d6f0fb1c435d670d71ac3d3660d718c3be7e0eedc835c5b0eb15435b6e0d6d9835b560e359435a6f0d699c374580db9c835a570d68d40083f08f5bc3447008f59c23c6a0c2d6c30b570c2d5830a3f0c28dc23c620bb5b82f3550bad8823c5a0ad5942b4720b2d582b4680aeda02b45a08e9bc2a47008e99c28c580a2d6024e7209b9c026b6c09ad5024c72094db82536209318023a5708e9340083704b5bc2247104b59c12c6b07d1981f34607c9381f24604b18c1ce7e0731f81cc7207293812c5b06ed8417c5505ed8c19c62066d5817b590611a01836805ed2c12a6e05ad8412a66056d501536304a9581356f04f1c01356704a9380082f0155bc1147101559c0546b03d1980f24601518c0d67e0351f80d47201516c0536a02e95805362014d6805d6f0251c00927c01759c084550169b80656e019588064660169580534200209c0146b00518c0126a0049880216e0049080123a00205c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 fullMask g_39 ep_39 1690 bds_39 (dagTraceF fullMask rootStock 10 f_39) (cur_39 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_52 : treeBlockF 1664 1690 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nj_39_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_7 (fun _ h1 h2 => treeBlockF_at nb_39_8 h1 h2)
theorem nj_39_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_8 (fun _ h1 h2 => treeBlockF_at nb_39_9 h1 h2)
theorem nj_39_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_9 (fun _ h1 h2 => treeBlockF_at nb_39_10 h1 h2)
theorem nj_39_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_10 (fun _ h1 h2 => treeBlockF_at nb_39_11 h1 h2)
theorem nj_39_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_11 (fun _ h1 h2 => treeBlockF_at nb_39_12 h1 h2)
theorem nj_39_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_12 (fun _ h1 h2 => treeBlockF_at nb_39_13 h1 h2)
theorem nj_39_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_13 (fun _ h1 h2 => treeBlockF_at nb_39_14 h1 h2)
theorem nj_39_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_14 (fun _ h1 h2 => treeBlockF_at nb_39_15 h1 h2)
theorem nj_39_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_15 (fun _ h1 h2 => treeBlockF_at nb_39_16 h1 h2)
theorem nj_39_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_16 (fun _ h1 h2 => treeBlockF_at nb_39_17 h1 h2)
theorem nj_39_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_17 (fun _ h1 h2 => treeBlockF_at nb_39_18 h1 h2)
theorem nj_39_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_18 (fun _ h1 h2 => treeBlockF_at nb_39_19 h1 h2)
theorem nj_39_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_19 (fun _ h1 h2 => treeBlockF_at nb_39_20 h1 h2)
theorem nj_39_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_20 (fun _ h1 h2 => treeBlockF_at nb_39_21 h1 h2)
theorem nj_39_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_21 (fun _ h1 h2 => treeBlockF_at nb_39_22 h1 h2)
theorem nj_39_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_22 (fun _ h1 h2 => treeBlockF_at nb_39_23 h1 h2)
theorem nj_39_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_23 (fun _ h1 h2 => treeBlockF_at nb_39_24 h1 h2)
theorem nj_39_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_24 (fun _ h1 h2 => treeBlockF_at nb_39_25 h1 h2)
theorem nj_39_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_25 (fun _ h1 h2 => treeBlockF_at nb_39_26 h1 h2)
theorem nj_39_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_26 (fun _ h1 h2 => treeBlockF_at nb_39_27 h1 h2)
theorem nj_39_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_27 (fun _ h1 h2 => treeBlockF_at nb_39_28 h1 h2)
theorem nj_39_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_28 (fun _ h1 h2 => treeBlockF_at nb_39_29 h1 h2)
theorem nj_39_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_29 (fun _ h1 h2 => treeBlockF_at nb_39_30 h1 h2)
theorem nj_39_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_30 (fun _ h1 h2 => treeBlockF_at nb_39_31 h1 h2)
theorem nj_39_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_31 (fun _ h1 h2 => treeBlockF_at nb_39_32 h1 h2)
theorem nj_39_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_32 (fun _ h1 h2 => treeBlockF_at nb_39_33 h1 h2)
theorem nj_39_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_33 (fun _ h1 h2 => treeBlockF_at nb_39_34 h1 h2)
theorem nj_39_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_34 (fun _ h1 h2 => treeBlockF_at nb_39_35 h1 h2)
theorem nj_39_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_35 (fun _ h1 h2 => treeBlockF_at nb_39_36 h1 h2)
theorem nj_39_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_36 (fun _ h1 h2 => treeBlockF_at nb_39_37 h1 h2)
theorem nj_39_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_37 (fun _ h1 h2 => treeBlockF_at nb_39_38 h1 h2)
theorem nj_39_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_38 (fun _ h1 h2 => treeBlockF_at nb_39_39 h1 h2)
theorem nj_39_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_39 (fun _ h1 h2 => treeBlockF_at nb_39_40 h1 h2)
theorem nj_39_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_40 (fun _ h1 h2 => treeBlockF_at nb_39_41 h1 h2)
theorem nj_39_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_41 (fun _ h1 h2 => treeBlockF_at nb_39_42 h1 h2)
theorem nj_39_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_42 (fun _ h1 h2 => treeBlockF_at nb_39_43 h1 h2)
theorem nj_39_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_43 (fun _ h1 h2 => treeBlockF_at nb_39_44 h1 h2)
theorem nj_39_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_44 (fun _ h1 h2 => treeBlockF_at nb_39_45 h1 h2)
theorem nj_39_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_45 (fun _ h1 h2 => treeBlockF_at nb_39_46 h1 h2)
theorem nj_39_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_46 (fun _ h1 h2 => treeBlockF_at nb_39_47 h1 h2)
theorem nj_39_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_47 (fun _ h1 h2 => treeBlockF_at nb_39_48 h1 h2)
theorem nj_39_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_48 (fun _ h1 h2 => treeBlockF_at nb_39_49 h1 h2)
theorem nj_39_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_49 (fun _ h1 h2 => treeBlockF_at nb_39_50 h1 h2)
theorem nj_39_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_50 (fun _ h1 h2 => treeBlockF_at nb_39_51 h1 h2)
theorem nj_39_52 : ∀ i, 0 ≤ i → i < 1690 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_51 (fun _ h1 h2 => treeBlockF_at nb_39_52 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 1690 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1690 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := nj_39_52
theorem lb_39 : LowerBin fullMask rootStock g_39 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def wg : List Gate := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3936413856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241320 * 2 ^ 32 + 3936413856)) (12 - 1) := by
  rw [show canon fullMask (4008241320 * 2 ^ 32 + 3936413856) = g_39 by decide]
  exact lb_39

end PEqualNP.Outside.L_meta_88159

theorem PEqualNP.Outside.L_meta_88159 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3936413856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3936413856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88159.table2_from_lowerBin (4008241320 * 2 ^ 32 + 3936413856) 12 PEqualNP.Outside.L_meta_88159.root_lb PEqualNP.Outside.L_meta_88159.wg 17 rfl PEqualNP.Outside.L_meta_88159.wfits PEqualNP.Outside.L_meta_88159.weval
