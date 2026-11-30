import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88221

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

def m_1 : Nat := 0x4444000044440000
def s_1 : List Nat := [0x404000004040000, 0x44000000440000, 0x44440000]
def g_1 : Nat := 0x4000004440000
def ep_1 : Nat := 0x440000000000000000000000004000000400000000400000400000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x4444000044440000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x4444000044440000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_3 : Nat := 0xc0c0c0c00000000
def s_3 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_3 : Nat := 0x4040c00000000
def ep_3 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_3 : ep_3 = edgePack 0xc0c0c0c00000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xcc00cc00000000
def s_4 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_4 : Nat := 0x4004c00000000
def ep_4 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_4 : ep_4 = edgePack 0xcc00cc00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcccc00000000
def s_5 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_5 : Nat := 0x44c00000000
def ep_5 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_5 : ep_5 = edgePack 0xcccc00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_8 : Nat := 0x4444444444444444
def s_8 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_8 : Nat := 0x4044404440444
def ep_8 : Nat := 0x440000000000440000000000004004000400040000404000400040000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x4444444444444444 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xc0c0c0c0c0c0c0c
def s_9 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_9 : Nat := 0x4040c04040c0c
def ep_9 : Nat := 0x400080000000408000008080004000800000000000000000000000000000000000000000004040004040000
theorem epk_9 : ep_9 = edgePack 0xc0c0c0c0c0c0c0c g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc
def s_10 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_10 : Nat := 0x4004c0044004c
def ep_10 : Nat := 0x40000000000048000000080000000000000000000400080000000800000000000000000004004000440040
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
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
def g_11 : Nat := 0x40004000c00
def ep_11 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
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

def m_12 : Nat := 0xf000f000f000f00
def s_12 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_12 : Nat := 0x100050005000f00
def ep_12 : Nat := 0x4000a000000040000000a000000000000000000000000000000000001000000000000000100050005000000
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x5555000055550000
def s_13 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_13 : Nat := 0x1115000015550000
def ep_13 : Nat := 0x440000000000000000000000004000000400000000400000400000011100000100000000000000000000000
theorem epk_13 : ep_13 = edgePack 0x5555000055550000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcccc0000cccc
def s_14 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_14 : Nat := 0x44c00000c4c
def ep_14 : Nat := 0x800000000000000000000000048000000400000040800000c0800000000000000000000044000000040
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_15 : Nat := 0x4000004440000
def ep_15 : Nat := 0x440000000000000000000000004000000400000000400000400000000000000000000000004000004440000
theorem epk_15 : ep_15 = edgePack 0xcccc0000cccc0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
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
def g_16 : Nat := 0x107000005070000
def ep_16 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_16 : ep_16 = edgePack 0xf0f00000f0f0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff0000
def s_17 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_17 : Nat := 0x17000000570000
def ep_17 : Nat := 0x40000000000000000000000000000000000000000600000002000000120000000200000014000000540000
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
def g_19 : Nat := 0x4044c00000000
def ep_19 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_19 : ep_19 = edgePack 0xcccccccc00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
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

def m_20 : Nat := 0xf0f0f0f00000000
def s_20 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_20 : Nat := 0x107050f00000000
def ep_20 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00000000
def s_21 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_21 : Nat := 0x17005f00000000
def ep_21 : Nat := 0x480000000000000000000000000006000a0000000000120000000000000014005000000000
theorem epk_21 : ep_21 = edgePack 0xff00ff00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_7
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff0000
def s_22 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_22 : Nat := 0x15570000
def ep_22 : Nat := 0x420000000000000402000000000000100200000000000015540000
theorem epk_22 : ep_22 = edgePack 0xffff0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_22_2 (Nat.sub p 64)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 64 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) i = true := nj_22_1
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff00000000
def s_23 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_23 : Nat := 0x155f00000000
def ep_23 : Nat := 0x4a000000000000040a0000000000001000000000000000155000000000
theorem epk_23 : ep_23 = edgePack 0xffff00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_23 : ∀ b ∈ bds_23, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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

def m_25 : Nat := 0x5555555555555555
def s_25 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_25 : Nat := 0x1115155515551555
def ep_25 : Nat := 0x440000000000440000000000004004000400040000404000400040011101000100010000000000000000000
theorem epk_25 : ep_25 = edgePack 0x5555555555555555 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_13
  · exact lb_18
theorem sub_25 : ∀ b ∈ bds_25, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xcccccccccccccccc
def s_26 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_26 : Nat := 0x4044c04440c4c
def ep_26 : Nat := 0x4400800000004480000080800040048004000400004040804000c0800000000000000000004044004440040
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 7, g_19), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_11, s_11, 5, g_11), (m_8, s_8, 5, g_8), (m_15, s_15, 5, g_15), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_9
  · exact lb_10
  · exact lb_14
  · exact lb_11
  · exact lb_8
  · exact lb_15
  · exact lb_1
  · exact lb_0
  · exact lb_2
  · exact lb_3
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf139d071e763c0c48d8512f2654689e2b294e3c5c35171d4d3415b3290949249201144224144807e2cfc01f803f007c08e45185121bc19a802c0001 0x1d46c05c6406c5c03b4c06b4805b4403b4006938039340393403c5e03c5d07b591d35106b4906b4104a4904a410395d039550394903941039390393103b581b35404a3806958039540792003a4a05a4606a3e03a3d03b5a05b5606b4e03b4d0395e0395d03936069350492e04922068161901407c5b1e45303b5f1c35e03b5b03b5a03b5705b5603b5303b5203b4f06b4e03b4d1a25f07a5b07a5708a5308a4f08a4303a3f03a3b04a3903a3703a3303a310395f0395e0395b0395703953181520394903943039410392f0392e0392b03927039230892207a4f07a4b07a4707a430394f0694b03947069430392f0692b03927069230784f0784b07847078430882f0882b08827088230681f07c5207b5f07b5b07b5707b5303a5f06a5b03a5706a5303a4d03a3f06a3b03a3706a330795e059560493e0692e1601407a5908a5104a3904a310395d03955039410393d03939039350393105c5a1445208a5f07a5b07a5708a5304a410395f0395b03957039530394d039310392f0392b039270392307c5e07c5b07c5307c5207b5f07b5b07b5707b5308b4f08b4303a5f07a5e06a5b03a5706a5306a5203a4f03a4d03a4503a3f08a3e06a3b03a3706a3306a320695f0795e0695b0595a069570595606953069520394f0394e0394d0693f0493e0693b06937069330493203c5e03c5d08b4908b4104a5904a5104a4904a410395d0395503949039410393e07932039290392108c5f07c5b07c5708c5304b5b04b5304b4b04b4303a5f1125e03a5b03a5a03a5705a5603a5303a5203a4f08a4e03a4b03a4703a4303a4203a3f04a3e03a3d0395f0395b03957039530394f0394e0394b03947039430894203939039330393107b5e05b5a05b5607b5207a520694906941049390493107c5f07c5b07c5707c5307b5203a5f06a5b03a5706a5303a4f06a4b03a4706a4303a3d0795e059560f14e0492e05b680b360083500d3480534004a4806948039440394407c590b4510a24e052420395d03955039310392d039290392503921039240602408c5e084520725e05a5a05a56052520394d039450392d0392508c5f07c5b07c570c45305b5a09352043420395f0395b03957039530394f0394b03947039430393d0392107b4f07b4b07b4707b4307a4e04a4b04a4304a4204a3b04a330394f0694b03947069430393f0893e0693b0393706933069320392f0784f0784b07847078430883f0883b08837088330382f07c5f07c5b07c5707c5307b5e04b5b04b5304b5204b4b04b4303a5f06a5b03a5706a5303a4f08a4e06a4b03a4706a4306a4203a3f03a3d03a350495f0795e0495b0495a049570595604953049520494f0894e0494b0494704943049420393f0393e0393d0481602014c134fbf34bb9347b4343b024fae24bac247ab243aa23fa823b9b237862337d14f7114b491471f1431713f1513b13137121331012f0e12b03127011230001f 15 32767 6 63 11 2047 20 1048575
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x841a0c183020427339cc07109c407101c406b19ac06b01a426901a016801a0062198806201802600180060017c1581d60057055813194031 0x249e0693882268124c1f81a3101409688f114034a007c5e0f8a40ed781da906b4e0d69af4935d92284a39094621a52434a0859390b2621a4a01c9205c586e8a00e53034a03604c6a080cc0a190120682c0b8b00f14171262d2400729816501581e2a0344606016d601da8263484a6800e4f02c982202046460884d03da785b4b0b68e1ed0c3d2785a4b0b48e1e90dc91fb823b6846ec48cc1ca78594b0b2940e51c2ca30393f3227c1a4ec1c9b869330d2640e4bc3495839270d2460e13d801faf03b5806ea40cd4017a702b4804e8408c2c0f87c5f0b8b61715c3e2987b5f0b6b616d5c3da9c834f8c69708d1df1a183a5f074ba1696c2d2d03a570b4ac0e9541d279824e0d4960e91c352186a420747e1a8ec1d1b86a33072be0e5781cae8694f7429c1a52c34a3869430d2841a4fc249f0693b0d26e1a4cc24990592f0b25c164b4340b20014 14 16383 6 63 11 2047 19 524287
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa702885a202784942a4048f063c08d0a3408d022447d31f407d01f407d01dc67701d425484777191064013184030f0434203280810200002 0x17162f2280394c0d2817013055ae4f350b84a0125401e34604600b8b17d142e9b004a60072981a50268365b04cae4b81a4a01c9255024980995cd40252855350094a130572a0a859460096c1609b01d3403a64094c1589702d2a06928072492c1b2981209b589e6a016d2271a00383c0d061305704caa05b4f1349e2692c4d2389a430b47e168ec2d1b85a331329e2652c4ca3899430b27e164ec2c9b85933a225f404ae6893cb1230709e0e0fc1c1d838330705e0e0ac1c13838230703e0e06c1c0b83813078be0f1782e2e83b5f076bdc0d701dad83b59076ae0ed4c1da96f351d06a016d3c2da585b470b6860e97c1d2f6725c074b60e9641d2b83a53074a412947312805a4f0b4961691c2d21e423fc2477688de91198395f072bc0e5741ca78394e072960e5241ca185942072820e4fc1c9d83937072660e4bc1c9583927072460e17a502e3d15c0d29022511c80a06a380746812530349c4713470028f0570249e370146c098d8130542205d688aac00e97035284415c0d2a0ec530249e4305c68028c8092001632024 14 16383 6 63 11 2047 19 524287
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf71f22fc50f140c30b0c0c3030c0bc1ef00bb06cc8a539e2d6d2d5d657015c0570148552013453464a4b125c4410c143000b04185030c003 0x8026c05a6403a5c04a5807a5403a507f02403c5f06c5e03c5d07b5f05b5b05b5707b5303b4f03b4b07b4903b4703b4303b4107a5f05a5b05a5707a5303a4f03a4b04a4903a4703a4303a418523f8423b812377e2330395b0595a03959039570395603953039510394703946039450393f0393e0393b0393703933079320392f0392b039270392305948089440493c059387b13405d687956003a5c06a507815c059507705c0483c06a3803a340494c0493c0593875134049307403405c5a05c5603b5a03b5605b4e05b4d04a3904a310595e059520694906941069390693105c5f05c5b05c5705c5305b5f05b5b05b5705b537c34f7a34b763477334303a5f05a5e03a5d03a5703a5505a5305a5203a4f06a4b03a4706a4303a3f06a3b03a3706a330395703956039550594f7214e0594b0594705943059420593f0493e0593b0593705933049320592f0692e0592d05a4f05a4b05a4705a430394f0394b039430392f0392b039270392305c5e05c5a05c5605c5205b5a05b5603b4e03b4d6524d632495d2455924104a3904a310395e059520394d0394903945039410393d0393505c585e4500394c069406c04c5725c05a5406928039246a02405b4f05b4b05b4705b4305a4f05a4b05a4705a436e23f6d23b6b237692330394f0394e0394b03943059420393f0393b03937039330392f0392b039270392305a4f05a4b05a4705a430394f0394b039430392f0392b039270392305b4f05b4b05b4705b4304a4f04a4b04a4704a4304a3f04a3b04a3704a330394f0394b039430393f0393b03937039330392f0392b039270392303b446546008b6c03b6404a605106c03b406346004b606226c03a645006c03b4003a304f03c5e45004a504e05c 14 16383 6 63 11 2047 20 1048575
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8111f44713190d5c2140c4f053c04e053804e013024c013004a092804a01280490518346011414404b960e80302081020008000470004000 0x3b4f03b4b03b4703b430694f0694b06947069430ab4f0ab4b0ab470ab438204f7704b5b047430430a83f0a83b0a8370a83305c5aa7458a64529f4508115f7615b5a157421530394d9e14c069419d1409c04c04c5e04a5a05a5604a450692904921048269802404c5e04c5d08b5908b5104a5904a518015d561550394d06949039450694104b4e0493c9505c9405092018910148a0208d2588c250890108a1408912408b4b08b439824e04a4b04a4304a429714f9614b93147901437f04f7404b530473f0430883f088330482f048238f01f8e01b8b0178801308c5b08c539a35e04b5b04b5304b5204a5f9925e04a5b04a5a04a5705a5604a5304a527e15f7315b521573e1530894f089430493f049330492f0392d0492b0692904927039250492304921048268702403b5c07b5403a5c07a54069280392405c688346007c5803c500394c069408204c04c54 14 16383 6 63 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6096032a8651cd992b1c5a3024504878b0a15c5437846f00d621869a9dc3fd0742cc688e6a159c23202c6848405100a001400280038607000818004 0x593f0593b059370593304a4f04a4b04a4704a430594f0594b05947059430492f0492b049270492303b4f03b4b03b4703b430394f0394b03947039430593f0593b059370593305b4205a4f05a4b05a4705a430594f0594b05947059430692f0692b069270692305b4f0894f0894b08947089430593f0593b05937059330784f0784b07847078430583f0583b05837058330781f0781b078170781305c5d05b42be25c04a51bd25005a4f05a4b05a4705a430395dbc15c06951bb1500594f0594b05947059430792f0792b0792707923ba05c08b6cb235c04b4c08a4804c6804b4c08a6008a301d36c07b5c06b4c079480394405c5006b4c079500393c0793005c5b05c5a05c5605b4f05b4e05b4db325f05a5b08a5905a5708a5308a5108a4f08a43b823f08a3b04a39b723708a3304a310795f0595b05957079531e14f079490794307941b613f0393d0793b06939b51370393507933069310892f0792b0c1270792304d6cb245804b5804a3808c5eb245204b5e04b520393d06939039350693104c5e08b5f05b5b05b57b3353b134905a5a9a2320795f0595b059570795306949039451a13f0793b08937079330792105b4f05b4b05b4705b4305a4e04a4304a4204a3b04a330893f0893b08937089330492f0584f0584b05847058430783f0783b07837078330482f048230781f0781b078170781305c5f05c5b05c5905c5705c5308c5105b5e04b5304b5204b4b04b4304a4f08a4e04a4b04a4704a4304a4204a3f04a3e04a3d0595f0595b05957059530794f0794b07947079430493f049330492f0392d0492b069290492703925049230492104826af02405c5a05c5604b5a04b5605a5207949079410393d06939039350693104c5dad35105b4f05b4b05b4705b4305a420395d069510594f0594b05947059430793f0793b079370793308c5f05c5b08c5905c5708c5308c5104b5b04b5a05b5608b4e04b4b04b4304b4204a4f08a4e04a4b04a4704a4304a4204a3f04a3e04a3d0795f0595b05957079530894f0794b08947079430493f0793904933049310492f0392d0492b069290492703925049230492108c5b08c5308b5e05b5604b4e08a528515f7c15b64157481530894f08943069390393504a5904a5104a4904a410394d06949039450694104b5b04b53a925e05a5604a3e8415f7a15b61157461530493f0493306929039250593f0593b05937059338315d791595f155451510393d0693903935069315e45004a40a304c3c15c0493ca1014a513fa413ba2137a0133 15 32767 6 63 11 2047 20 1048575
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd2989026 0xc045e05b5a08a5f05a5b05a5708a5304a490795f0595b05957079530694903945079310892f0792b089270792305a5908a5104a3904a31079410393d06939039350693105c5e05c5305c5205b4fc034e05b4d05a5f05a5b05a5905a5705a5308a5108a4f08a4305a3f05a3b04a3905a3705a3304a310595f0595b05957059530794f079430593f0393d0593b06939059370393505933059310792f0792b0792707923 12 4095 6 63 11 2047 20 1048575
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_6 (Nat.sub p 192)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x5a7e034e0169774972e9285d15cba2a17417005a3daa3fb546f6a4fed49b80b43b16a76514ac5a480a4faf0480292eb5a880a4701486028fea52f00a3b9c8b13914a809fd013ba3099404de840a501339c8a13853270a04e04c0146f0ed7a1d2f4424e8829f1052e502e4a0508828f22062440a441438803f1006e312c462508802f1450224924401387048028cdf91fbf23b828c104131f91bbfa6c7f048fc8cc04a7b934f7b268e4d2ddeb03b95c770b8e4d1dd09a3a03472686e453804a5a535c4a6a2d28fda51db604c6946ed4091a519a53504a4b89494196302523f628c0c49b1291dadc605b8a0bd1416db02e2505b098948dd4e3029a6c576a0a697151a82a15053048948cd2c97a592b4e6a09cd012c93a615c4b2469417004a39034f4726840d2d0eb02195c430b840d1cfc9a2002c3f06840d0ced269e4503b48a40538851f90a3b358a06a130d42010a37320506409085199083f210765a930b520108372a078540d084199082f210564ad2095a01082723460444d0841190014012863114c75a88c35e1b6a83097c640a0c1520127e2c050049d8a4520126e024cc452f0092f0f29c024ac35a4024530a8a21493811a902c52054bc0c0901529023420124e0405004918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 194 bds_26 (dagTraceF m_26 s_26 8 f_26) (cur_26 0) s_26 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 194 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 194 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := nj_26_6
theorem lb_26 : LowerBin m_26 s_26 g_26 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f0f0f0f0f
def s_27 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_27 : Nat := 0x107050f05070f0f
def ep_27 : Nat := 0x4000a000000040800000a080006000a00020000000000000000000001020000000200000104050005040000
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_12
  · exact lb_16
  · exact lb_20
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_27 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 1 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 1 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff00ff00ff
def s_28 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_28 : Nat := 0x17005f0057005f
def ep_28 : Nat := 0x400000000000480000000800000000000000000006000a0002000a00120000000200000014005000540050
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_17, s_17, 5, g_17), (m_21, s_21, 5, g_21)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_17
  · exact lb_21
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff00ff00ff00ff00
def s_29 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_29 : Nat := 0x1100150015001f00
def ep_29 : Nat := 0x4000a000000040000000a0000000000000000000000040004000e0011001000100010001100150015001000
theorem epk_29 : ep_29 = edgePack 0xff00ff00ff00ff00 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_12
  · exact lb_0
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x3c511c6b8da50682e321416040b818540a2411106b87a5038ae1a540a240582c241206080546010100c9004492069cf94f74a5b051d4286984f44259811c8086381f180d8805c1026001f 10 1023 4 15 10 1023 17 131071
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 33 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 33 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff
def s_30 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_30 : Nat := 0x155f00001f5f
def ep_30 : Nat := 0xa0000000000000000000000004a000000400000040a00000e0a00001000000010000000155000001050
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_23, s_23, 5, g_23), (m_5, s_5, 4, g_5)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_14
  · exact lb_23
  · exact lb_5
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffff0000ffff0000
def s_31 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_31 : Nat := 0x1117000015570000
def ep_31 : Nat := 0x440000000000000000000000006000000420000000600000402000011120000100200001114000015540000
theorem epk_31 : ep_31 = edgePack 0xffff0000ffff0000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 6, g_22), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_13, s_13, 5, g_13), (m_1, s_1, 4, g_1), (m_24, s_24, 5, g_24), (m_6, s_6, 4, g_6)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_15
  · exact lb_16
  · exact lb_17
  · exact lb_13
  · exact lb_1
  · exact lb_24
  · exact lb_6
theorem sub_31 : ∀ b ∈ bds_31, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab94c4a415202901442a204f1270534277224b885005e001 0x96b45a4a2d23128f58262392da0948e494c24248522c251717896b45a5e252d12958b4a4b1311c96c84a4724a51212c290e97494b43a561d2a8e8f94464395e1cae96528b28d013e30990e4b8925a48522c251717894b43a561d228e8f92464595e24ad12558b2a43945709f144c8b0a43a341c9a0e8d0d0807144340c1a060d090c35259a50e97944a4924a1d230e8f502bc495a24ab18548a29441461c9e9e148f094781a340c12d3c968e4a4b2521968ec729e494b1ca39250cb27639371c979e48cb076583a2c1b960d8d05e6823340f8e06c702e681325259690c729e494b1ca39650c725e79232c2796138909648472c2196108d05e6823340f8e06c702e68132da792d1c94973243891d8e53c9296394778a1b44ec726e392f1891881082074001f 13 8191 5 31 11 2047 17 131071
def f_31 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 21 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 21 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 21 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 21 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff
def s_32 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_32 : Nat := 0x15571f5f
def ep_32 : Nat := 0xa0800000000004200400000000004020e0a00000000100210000000000015541050
theorem epk_32 : ep_32 = edgePack 0xffffffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 6, g_22)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_22
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 6 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffffffff00000000
def s_33 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_33 : Nat := 0x1117155f00000000
def ep_33 : Nat := 0x448000000000006004a000000000006040a0000000011121000000000001114155000000000
theorem epk_33 : ep_33 = edgePack 0xffffffff00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 7, g_19), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_18
  · exact lb_20
theorem sub_33 : ∀ b ∈ bds_33, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 7 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def g_34 : Nat := 0x1117155f15571f5f
def ep_34 : Nat := 0x4400a000000044800000a080006004a004200400006040a04020e0a11121000100210001114155015541050
theorem epk_34 : ep_34 = edgePack fullMask g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 9, g_26), (m_31, s_31, 8, g_31), (m_33, s_33, 8, g_33), (m_27, s_27, 7, g_27), (m_29, s_29, 7, g_29), (m_32, s_32, 7, g_32), (m_28, s_28, 6, g_28), (m_25, s_25, 6, g_25), (m_30, s_30, 6, g_30), (m_22, s_22, 6, g_22), (m_13, s_13, 5, g_13), (m_12, s_12, 5, g_12), (m_21, s_21, 5, g_21), (m_18, s_18, 5, g_18), (m_17, s_17, 5, g_17), (m_6, s_6, 4, g_6), (m_16, s_16, 5, g_16), (m_8, s_8, 5, g_8), (m_20, s_20, 5, g_20), (m_7, s_7, 4, g_7), (m_24, s_24, 5, g_24), (m_23, s_23, 5, g_23), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_31
  · exact lb_33
  · exact lb_27
  · exact lb_29
  · exact lb_32
  · exact lb_28
  · exact lb_25
  · exact lb_30
  · exact lb_22
  · exact lb_13
  · exact lb_12
  · exact lb_21
  · exact lb_18
  · exact lb_17
  · exact lb_6
  · exact lb_16
  · exact lb_8
  · exact lb_20
  · exact lb_7
  · exact lb_24
  · exact lb_23
  · exact lb_1
  · exact lb_0
  · exact lb_2
theorem sub_34 : ∀ b ∈ bds_34, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb180b084accfa1ec972b8bed8b037fed7e8573eb714a65af63c756b54edf45e442cc3aa1370e2ee12b4e2b402b4029c61f2b1e431e401c8710ef06a900590001 0x805b01f1540784f0058140a49b82826d09c954262540949382324d0128f82123d0224b40992a074498089250224900582601209003c6f1151b84346b00f19c424630fd18806b6f012dac06b67012d8c06b4f01ad3403b4b00ed1c06b450f49bc3a26e0d49ac07a6a0c499c07a660a898c1c26201693c05a4e01693403a3f00e8f80996f02659c0994f00e51c0493f01a4dc0992f0224b4099270224940586e00e1180483e016098048240160587046f1b11ac6846717118c05b6f016db805b6b168da805b67016d9805b6311cd8805b4f016d3805b4b00ed2805b4700ed1805b4306cd0806a6f0129ac06a6701298c06a4f01292c06a4701290c0996f02659c0994f02651c0593f0264f4059370164d40492f01a49c0586e0161180483e0120b80581602b5f803d7d00f5d40ad7200f1d803c7503f1780ac5d02ad3404b49032d1404b410169f807a7a0169d80aa7201697803a5a00e9580fa5201693805a4d0169300aa4a0169240fa4801691805a4501691007a4201690407a400128f80fa3a0168d804a3201e5d80f95e01e5380894c0161d80585e0161380584c0160d80593c03e4c00583400f5f40ad7a02b5d803d7500f1f803c7d02b1780ac5d032d3404b49032d1404b410169f807a7a0169d80fa7201697803a5a00e9580fa5201693805a4d0169300fa4a0169240fa4801691805a450169100fa420169040fa400128f80fa3a0168d804a320365d80f95e060518089440161d80585e016118058440160d805a4c02e92005a4403e9000584c02b1f804c7d0131d404c7202add804b75058d7803b5a00ed5804b52012d3804b4d0169f807a7a0169d80aa7201697803a5a00e95813a5201293804a4a01291804a420128f804a3d0128f004a3a0168e40fa380128d805a350168d004a320128c404a3001e5d80515e0161d80585e012118048360160d005a5c00e95005a4c02e92005a4403e9000415c0225300585c01613004c7d0131e80ac760131d413c5e0131480cb7e012df41435e00ed6803b56012d4804b4e012d3405a7e01e9e805a7604e9c805a5e00e96803a5604e94804a4e01292804a4601290804a3e0128f404a3c0128e805a3903e8e004a360168d405a340128c804a310128c00d97600c578049360224d005876016178048460120d8058340169b00fa680169900fa600205d00896401619013c7e0131c804c5d00f16803c560131541237e012de80ab76012dc80cb5e012d7403b4e00ed3405a7e03e9e805a7603e9c805a5e00e96805a5900e96003a5603e94805a5104e94004a4e01292805a4903e92004a4601290804a4101290004a3e0128f404a3c0128e805a3903e8e004a360168d405a340128c804a310128c00717603e57805876016178048460120d80583401f1bc07c6b01f19c07c6301edbc07b6b01ed9c07b6303ed3c0fb4b03ed1c0fb4301659c059660165940794f03e5380794b00e5280794700e5180794301e5080793f0124f80793b01a4e80793701a4d8079330124c80fc6f02b1ac0ac6703f18c13b6f02adac0ab6704ed8c0fb4f03ed2c0fb4703ed0c0da6603e9380596f0165b80596d03e53c0f94e03e52c0394a03e51c0394603e50c0f94203e4fc0493e03e4ec0693a03e4dc0693603e4cc049320161980584e0160d80fd6e03f5b40fb6903ed8403b5d016d6403b55016d4406a5d01296406a5501294403c6f03f1ac03c6703f18c13b6f04edac13b6704ed8c0fb4f00ed2c0fb4900ed1c0fb4304ed040f96f0385b80f96b01e5a80f96701e5980f96303e5880594f0165380594d03e4fc0493e03e4ec0693a03e4dc0693603e4cc0493201b5b806d6d00ed740fb5900ed540fb5101a9b406a6501697404a5901695404a5101a8f80fa3203f1bc0fc6b03f19c0fc6301adbc04b6b01ad9c04b6301ad3c06b4e012d2c06b47012d0c0fb4201a5bc0c16e01a5ac0696a01a59c0796601a58c0696201a53c0f94e01a52c0394a01a51c0394601a50c069420164dc059360164d407c6a01f19807b4e01ed340fa490249040596e036588059390164c4058660161380583e016098094700209b007a6403e4a00592401609008b6f01edac08b6901ed9c08b63028d840db5f01ed6c07b57036d4c08a6f01e9ac07a6702298c0da5f01e96c07a5703694c13a3f03e8ec0fa3701c8cc0596f0165b80595f0165780595b01656405953036548059510164fc0593b0164dc059330164bc0592b01649c059230161b8058560160f80582603e4a0059240160900425c00e95008a4c03e9100492c0124800582400f1bc0fc6b00f19c0fc63022dbc08b6b022da808b67036d9808b6304e9bc0526b04e99c0326303e93c03a4b00e91c0fa430228fc08a3b0228dc08a330165bc0596e0165ac0596701658c0f96200e52c0394a0165240394700e518059430165040393700e4d80592f0124b80592b01649c0592301248805866016138058360160980fc6f0651ac0fc6705d18c13b6f054dac13b6704cd8c13b4f03ed2c0fb47044d0c05a6f0169b805a6b0409a805a6701699805a6303c98805a4f01693805a4b00e92805a4700e91805a4303490805a3f0128f805a3b02c8e805a370168d805a330128c8061660085380586601613805836eccd7fa835be80d5f37353c5097f0325bbb495ed5253b088feba23babc8de7223395c57dc21576504fd881375e04bcf012736417ca205722c0fc7f0371c80bc1a02700405c0003f 16 65535 6 63 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9408488408406506216016005a34e64c14c04a132c3202e22c12c02c0263149140121085080080080061060003000000 0xf91c03c6c171839278a09c07a64161b05824d95ba856df0da7b3610ed745b590ed545b511a9743a591a9543a51265b49965225748955c09906b44dc950892412093937c1edd3825cd88f0583412090582416053457c0f1f05c70cd1806b7c0edc2927c1e9a2f260c85f0587c16093026cb04905824809b2c26416092837cbcdd2e264b49704a4c1e8f2b124160d0482480492424c888f099287c4905824909522254784904824 12 4095 5 31 11 2047 18 262143
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x838902159f9afd04bd09119104a14342808500ee71d813b007210e401ac735806908d201a4033846700be40ee41d022d3456108890b1815042a00015 0x184953011e5f1240904812d32012805a3cbc460160d01ebe8dd7a1baec0f5d41e3f03c7d1b8bc371742dbf07b7a0b6ed60dc82daf03b5a0b6b20ed601dab423520b6a2fcd402da705b4d0b6999cd282da4e63480b68c16d142da2633420b68270d003526e224a0949212922e92306a450d488129044ca6899451327a164d42c3f038560b08c16110241f0482e0b02c1f1a83e3303b6e0b6d416d981db107b4e0f69a1a8f4251c86a3509462224f4449a8586e0b02c1f1bc3e3587c670f8c61adbc35b686b670d6ca12d8c35a784b4b0d68e12d0c2d3385a660b4ca1e93ed92707a4b074941e91c1d2307a430f484128fc251f0796f0f2ce2653c4ca38493f0d26e1e4bc3c96879271124a161b82c13048240b02c0e9b1b13405a64074c1589301d2204b480d689549701d2a05a4c074900e9102d2005844a64b08c9401d225646eaa8c416db81db503b660b6c4d8d3919a686a3d094721a8d425188893d1126b3891299ae03b54a44f8d88f035ae04b504a4b80e92269205015c0b0b92c95271262424c964888cd7269aa4c27c944c8129301d1e4912409049651bc6e358dc67b08c61adbc35b684b6b0d6ce1ad9435a784b4b0d68e12d0c2d3785a6e0b4db5c93ea1275124b074953c91c1d234824338484128fc251f0996f132ce2653c4ca38493f0d26e264bc4496899271124a1ad7222b703d6d076ba1ad543d3507a66074ad189542c370385e0907c0e0982c0b06b440b48911171e13e07a740b498d89202d2205a400b0880e0901ebe04b480d688ec9f03d3a05a4c0f490169102d20038540b0880e09035a203c6e078da1ad3609a5403460d68a1ad11f13687a6a0f4cccc9942d2687a4a0b48c169142d220586e0b08c120f82c1305816 15 32767 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x80e780037ec57e8173eb718971416d5063e6604e57644e6444293fd1342f340031c92e8d23eb1ed41a52161109340843050d0443038301490005000000000000 0x5ebf03d7d07aea375c81e3b03c75178bc3717425a684b490968a12d046d3f04a7a0f4ec129c85d2f03a5a074ac129483d2704a4d0f49812928252484a481b48c12914652204a4209482129004ca6899450925a264942c2f048360904c12d30651e04a30176f9e0d7025a604a481948812d301ebe8dd7a17aec0f5d41e3f03c7d178bc3717425a684b4a0969212d23e9a304b451968812d07c93f04a7a0f4ec129c85d2f03a5a074ac1294be12704a4d1949812928252484a48f648c12914652204a4209482129004ca6899450925a264942c2f048360904c2f1d3c23403c64076d812da01db204b6009470328d0651a0bc6ef08c412db81db503b66096c42ed3865a684a4d0948a128f4251c84a3509462224f4449a84d6f09adc135b45db78db6b176cfe4d8c5daf83b5d196b7dcd645dab83b55196a632d44253584a69094ce1298c253084a57094aa128fc251d84a3709466265bc4cb38995f112ba2655c44aa8993f1326e124bc24938583e0904c1f1a83e3303b6e096d412d981db107b4e0f69a128f4251c84a3509462224f4449a84d6f09adc135b43db783b6d0f6d61eda43db383b650f6c7d4d843daf87b5b0f6ae1ed4c253784a6d094be1296c252c84a53094a2128fc251d84a37094661e5bc44b6879670f2ca1e57c3cab8993f1326e124bc249383c6f178d60f19c5e318bb6f176dc2edac3db50bb670f6cc2ed8c65b104b4f0969c12d34253784a6b094ce1298c1d2584a490748e1290c252083a370746a265bc4cb38994f0728e264fc449e899371126a124bc24938bc6ffc8d62f19fd23184b6f096d612d9c25b184b4f0969612d1c25a184a6fec4dc129ac253504a67e84cc1298c253104a4fe649c1292c1d2504a470748c1290c25210996f132ce2653c4ca38493f0926e124bc2496849271324a16138241b048260b4dc169a82d33362620749c0e9281d2303a420747c224b444928586e0708c120f81c13038240b02db99f81f3e8dc7a078f20f1d81e3883c66078ca16df83dbd05b76b26e40edb81db683b6c076d416da789b403b660b6ca16d901db103b61076c00ed381da503b49076900ed181da105b418a6800e9b4253486a65074c20e5b44cb28993d0b26a161f81c370386c0708c120f8241705816076b110d402da66f3480b688d8d00252406a440b088371b86e3105a6e074d40e9982d3105a4e074940e919b12104a3e1125a224946ebf03d7d07aea375c81e3b03c75dc8bc371742dbf07b7a0b6ec36dc82daf03b5a076ad0cd482da705b4d0b69836d282da4ed3480b68c16d142da207b420b6821ed00352684a490d48a129044ca6899451327a164d42c3f038560b08c16110241f0482e0b02c16db83db505b661b6c416d788dad05b562f6a40ed381da503b4607684264f42c9a8586e0b0bc0e118241f0482e0b02c0f1b86e3105a6e0f4d4169982d3103a4e074940e9181d2103a3e1125a224942c37038460907c120b82c0b05a6e154d416998453105a5e0f4b4169586d2903a3e074740e8d81d190586e0b0bc0e0d824170481e07cfc379f41ebf6b57c078fc0f1f41e3703c691b8c40f1841dbf05b7d0b6f80ede81dbc83b78076ec0edd41dba03b720b6e3a8dc02db707b6a0b6cc36d881da703b4a0768c0ed081d3f06a7d0d4f80e9e41d3a83a72094e2129c01cbf0997dd22f80e5d41cb90993d0b26a0e1f82c3e0586e0708c120f8241705816074b01e9402d2203a6e0b4d4169981d3105a4e074940e9183d2104a3e1125a224942c370581644471848d02c1a1e238be468160d109a45e344764f994992a92e05a4cc8248161102412413500b69884d00352205844 16 65535 6 63 11 2047 19 524287
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb428b382b1c7a6ad9beb96d496428b2d88c988c085cc79b179416f296e826d4563a75f90552a4a6b416440443f8336263486314d262d21d11e0f13e90a660029 0x5d6f05d6e05d6d03b6f03b6d03b5f07b5b07b5907b530fb5107a6f06a6d07a6b04a6907a6706a6507a6304a6107a5f07a5b07a5707a530fa3f03a3b03a370fa330796f0896d07967079650795f079570993f039370992f099270586e0386c0585e0581605b4c0583405d6c04d6804d6405d6004a5806a540586404e7e04e7d03c6d9d46903c650cc619c37e05b7a07b7605b7206b6e05b6d06b6c05b6a05b6905b680cb6605b650fb6405b6205b6105b600da7a04a790ca7604a710ca660ca650ca4e9024205a3d04a3906a3504a310996d099650593d099350587e058660586403846038360482e058160dc7e05c7a07c7605c720db7e04b7d04b7504b7204b4d04b4904b4504b410ca7604a750ba5e03a5a03a5604a5205a4e04a4d05a4c04a4a04a4904a4805a4604a450fa4404a4204a4104a4004a3e04a3d0594d099450492d099250587e03856038460483e0482605824058160db6e05b6a07b6605b6218b5e05b5a11b5605b5205a3d04a3906a3504a310593d099350586e0585e03846038360482e0581605b4c0583404e7e04e7d0cd7e9957c03c7d0cc7903c75984710cb7e05b7d0fb7c05b7a05b7905b7806b7605b7506b7405b7205b7105b700db6e05b6a07b6605b620ca7e0ca7d0ca6e04a690da6204a6105a3d04a3906a3504a310997d099750593d099350587e0587c0586e03846038360482e058160db7404b6806b6406a6c04a6805a6404a609524c03a449546e05c6204b4d04a4904a410594d099450586e03846058360482e058169647e05c7a07c7605c7204b7d04b7a0db7604b750bb5e04b5204b4d04b4904b4504b410ca7e04a7d0ba5e04a5d9425c03a5a03a5604a5503a5404a5205a4e04a4d05a4c04a4a04a4904a4805a4604a450fa4404a4204a4104a4004a3e04a3d0594d099450492d099250587e03856038460483e0482e0482c0581604b449257a03d760fc7e05c7a0fc7605c720bb7e0cb7a0bb760cb7203b5e04b5d04b4e04b4d04b4c0ca7e0ba7203a5a03a5903a5604a5105a4a04a4904a4805a4606a4506a4404a4103a3603a350594d099450993d099350587e038560384605836058340482e0581606b6c0fb640db6c05b680db6405b600586c0fc7e05c7a0fc7605c729037e04b7204b5d03b5a03b5603b5504b4d04b4a04b4904b4805b4604b450fb448f27e04a7a0da7604a7203a5e04a5d05a4e04a4d05a4c03a3e03a3d0594d099450492d099250587e03856038460483e04826058240581606b6e06b6d0db4e03b4a03b460db4206a6d06a6506a4e0fa4205a3d04a3905a3504a310893d0893506c6f06c6e06c6b07c6a06c6706c6606c638d46203b6f0fb6b03b670fb6303b4f03b4d06a6f04a6b06a6704a6305a4f05a4e05a4d06a3f06a3e03a3b04a330fa320996f099670694f0894d06947069450993f039370492f069270586e0584e0384c038360482e0581603c6fa146b03c67a046305b6f9f36e05b6b05b6a05b679e36605b6305b629b26f9a26b97267932639124f03a4b03a478e24305a3f05a3d05a3b04a3905a378c23505a3304a310996f099670994f039470593f0593d05937099350992f099270586e03846038360582e0581603c6f03c6d03c6703c6503c6303b6703b6603b6503b4f03b4e07a6f07a6b07a6707a6303a4f03a4b03a4703a4307a3f06a3d07a3b04a3907a3706a3507a3304a310796f079670394f039470793f0793d07937089350992f099270bb7c04b4c0ba4806a4404b4c06a3c0ba3003c6f03c6d03c6b03c6703c6503b6f03b6e03b6d03b4f03b4e8626f0ba6b0da670ba6303a4f03a4b03a4703a438923f06a3d0ba3b04a398823706a350ba3304a310996f099670394f039470993f0893d09937089350992f099270384e0582603b6c04b6803b6403b6004a3806a3403b6e03b6a03b6604b6203b4e06a3d03a3903a3503a310893d089350384e0582604e7e04e7d03c7e07c7a03c768647203c6e03c6d03c6c0cc6a03c698546803c6603c6503c6406c6203c6106c6003b6d03b6903b6503b610ba7a04a790ca7604a710ca660ba6503a4e06a4d06a4c03a4903a4503a4204a4104a4003a3e03a320996d099650994d039450384e0383e0582603c6e07c6a03c660dc6203c5e11c5a03c5618c5206a4d03a4903a4504a410994d039450384e0383e0582603b6e04b6a03b6603b6203b4e0ca6e0ba6206a3d03a3903a3503a310893d089350384e0582604e7e04e7d0cd7e8357c03c7e03c7d03c7c06c7a03c7906c7803c7603c7503c740cc7203c718247003c6e07c6a03c660dc6203b7d03b7903b7503b710ca7e0ba7d0ca6e04a690ba6204a6106a4d03a4903a4504a410997d099750994d039450384e0383e0582603c6f03c6b03c6703c6306b6f0bb6e06b6b06b6a06b6707b6606b6306b6203b4f03b4e06a6f06a6e04a6b06a6704a630ba6203a4b03a4a03a4703a4603a4303a3703a3603a350996f099670394f039470693f0693d06937089350492f0692703c6f03c6e03c6b8a46a03c6703c6603c638746203b6f03b6b03b6703b638426f0ba6b812670ba6303a4f8024d03a4b03a4903a4703a4503a4304a4103a3f03a3b03a3703a330996f099670394f0994d03947039450393f039370992f099270384e0383e05826 16 65535 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc8ff903e63751fe68fcc07960e7adcf01942b0a7e101acd7474a8a14d8f855901260203bd2701ee001c003743679cce0598126733852499c4928024 0x4b50bd25c03a540ca4c03a480ca4404a4003c7cbd4700bb7c05b7803b740cb7003c7d05c7903c75be47104b7d04b7904b7504b6d04b6a07b6604b65b834e04b4205a7e04a7d0ca7c07a6e04a6dbc24e03a4a03a4604a4204a3e04a3d0997d059750492d099250587e0586e0581604c5c05b4c04b4804b4405b4004a3806a340cd7c0ca7c03c7d05c7903c75ba47105b7e0bb7d0bb7c05b7a05b7905b7805b7605b7505b7405b7206b7106b70b936e07b6a07b660cb6204b4e04b4d05a7e06a7d06a7c04a7905a7505a7204a7104a700ca6eb826203a4a04a4903a4604a4103a3603a350997d059750993d099350587e0586e0581604b4d04b4503a6a07a66b624603a4504a3e03a3d0586e0581603d6e03b5d03b5903b5503b5104a5d04a5904a5504a5103a3e03a320895d089550586e058160fd7c03c7e03c7d03c7c03c7903c7505c7203c71b547004b7d04b7904b7504b7103b4e04b4d03b4503b4205a7e03a7db427c03a7a03a7903a7805a7603a7505a7403a7203a7103a70b326e03a6a07a6603a6203a4603a4504a3e03a3d0997d059750392d099250587e0586e0581603b6e03b4e03b4a03b4603b4203a4e03a4903a4204a4106a3d04a3905a3504a310893d089350586e0583e058160cb7c0583c0eb6d05b6905b6508b6103a6d03a6903a6503a610696d0496905965049610586e0585e0583e03c7e03c7d03c7c05c7a03c7905c7803c7603c7503c7405c7203c71b147003c6e07c6a03c66b046203b7d03b7903b7503b7103b4e03b4d06a7d04a7905a7504a7103a4e0ca4d03a3e03a3903a3204a310997d059750394e0994daf14c03945039420587e0586e0384e0584c0581603b5803b5404b4806b4406a4c04a4805a4404a4005824a836e04b6204b4d04b4aac34604b4504a6a07a6604a4d04a4a05a4604a4505a4403a3e03a3d0586e048260581604d6e06b5e03b5d03b5506b5204a6a07a6606a5604a5506a3e04a3d0586e048260582405816a957c03b7ca837004d6e03b5d05b5903b5506b5104a5d03a5904a5503a510895d089550586e0585e0581604824a557c0585c05c7e03c7d03c7c05c7903c7505c72ad471ab47005b7e04b7daa37c04b7904b7504b7204b7104b70a736e04b6204b4d03b4a03b4604b4505a7e04a7da627c04a7a04a7904a7805a7604a7505a7404a7204a7104a70a426e04a6a07a6604a620ca4e04a4d03a3e03a3d0997d059750492d099250587e0586e04826058240581605b6f03b6d05b6b05b6905b6703b6505b63ce361cc35f07b5b07b57cb35305a6fc626d05a6b04a6905a6705a6505a6304a61bf25f07a5b07a57bb253b723fb223bae237a32330596f0996d05967059650995f079570993f099370992f099270586e0585e0581603d7e03d7d03d750dd720dc7e05c7d0fc7c07c7605c7507c7405c7203b7603b7503b5e0db5d05b4e05b4d05b4c9225d03a5505a4d04a490fa4504a410ca3d04a390ca3504a310594d099450993d099350587e038560384605836058340582e0581603d7d0dd7a03d7603d750fc7e05c7d0fc7c05c7a07c7605c750fc7403b7e03b7d03b5e0db5d05b4e05b4d05b4c05a4d04a490fa4504a410ca3d04a390ca3504a310594d099450993d099350587e038560384605836058340582e0581605d6f05d6e05d6d0db6b0fb6903b670fb630fb6103b5703b559c26f0da6b0da67962630fa5f06a5d0fa5b04a590fa5706a550fa5304a510fa3f03a3b03a370fa330996f099670995f0895d09957089550993f039370992f09927 15 32767 6 63 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb55b6222c015782995908aa10041048182fd19fa03d487a80f405e803bc563d0bc2d3afa01d40007a18e8318d11dd03b005c689c7138026043e3801f 0x3c7e07c7a03c76e047203c6e03c6d03c6c05c6a03c690dc6803c6603c6503c6405c6203c6105c6003b6d03b6903b6503b6103b4e03b4d05a6d04a6906a6504a6103a4e0ca4d03a3e03a3903a3204a310596d099650394e0994ddf14c039450394205876058660384e0584c0383e0582603b5404b4806b4406a4c04a4805a4404a400582404a680da6404d6c0585403c6ddd46903c6505c61dc37e04b7204b6d04b6904b6504b6104b4d03b4a03b4604b45db27e04a7a07a7604a7205a6e04a6d05a6c04a6a04a6904a6805a6604a650da6404a6204a6104a600ca4e04a4d03a3e03a3d0596d099650492d0992505876058660584e048360482605824ef36f0db6b0db67ee36305b5f03b5d05b5bed35905b5703b5505b5305b51eb26f0da6b0da67e926305a5f05a5d05a5b04a5905a57e725505a5304a51e323fe123bde237da2330996f099670595f0595d05957099550993f099370992f0992705866058560583e05826d835c04b4cd624806a44d223404b50d634c04b4003a5804a5006a4403c5805c5004b4cac25006a3cd1230d414c0584cd223c04b48d1344d025c06a4c0582403c6f07c6b07c6a03c6707c6603b6f03b6e05b4f05b4e05b4dc326f07a6b07a67be263ba24f03a4bb524903a47ad243ab241d723f06a3dd523b04a39d323706a35cf23304a310996f079670994f039470993f0893d09937089350992f099270586e0581607c6a03c6603b4e06a3d04a3906a3504a310893d089350586e0581605d7e03d7dcd57c07d6e03d6d03b7903b7503b7107b6a03b6903b6603b6103b5603b55c927d04a7905a7504a7103a5d04a590ca5503a510997d059750996d079650395d099550587e0586e0581603c7d05c7903c7503c6d07c6a07c6603c6505b7e0fb7d0fb7c03b6e03b6d07b4e07b4dc827d04a7905a7504a710ca3d04a390ca3504a310997d059750993d099350587e0586e0581606d6c03d68ca56403d6004a5806a5406b6c04b680fb6406b6004a3806a3404b6e07b6a07b6604b6206b4e06b4d06a4d06a4505a3d03a3905a3503a310893d089350586e058360581604d6f04d6ec936f07b6b07b67c836306b5f03b5d06b5bc735906b5703b5506b5306b5104a6b07a6a06a6706a6604a6305a5705a5605a5506a3f06a3e04a3b06a3704a33aa2320996f079670695f0695d06957089550993f099370492f069270586e0581607b6a07b660cb4ea9342c524e03a4a03a46c124204a3e0892d089250586e05816c246803c6403b6cc13680fb6406b60a82400482403c7cc24700bb7c05b7803b74c13700583405d7e0cd7dc457c04d6e04d6d03b7d05b7903b75c337103b5dc035903b550cb5104a7905a7504a7107a6a04a6907a6604a6107a5607a550ca3ea72320997d059750995d099550587e0586e05816 15 32767 6 63 11 2047 20 1048575
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xee81dc07b807643ec81d513aa07483e901d203a4073c3e01f999ee3452e693c90391fc2b6266810aa993289d64378c6d08d610fec1e8413a82210011 0xfe2547e12a012491ea048fa1540249e056061e8028f82540ac92016091ec2a8f513c7a00a40c9ba044db012558012a3fc939fa49a04a3e7d91ebe4498092480582d7b8153cc0980b04a0582401e37c751ba368d603c678d231c591880d6de04b6b035b3812d8c0d69e06b4d01da580ed1c0d68b1426f889374309ac0f4d50926703d3341098de44c406a4f0352701a9340747e03a3e0249f0261bc130ce0984f01c238120fc0d06e0982f02c1682609c0b04b7546fb8a35db519eb48c606b6faa1b7544dae9e6d406b67a59b3524d8e746c406b4f9a1a74a8d2c0769406b4701da347cd0de268406a6f0253581a99c094c606a4f0252581a91c094860493e024970261bc130ce0984f04c238260fc0b07a0683702c1a8120bc0d04e0dd7e01ebe8175b807ada05d6c03dbd00ede4076ec03b7102db500eda41b6d003b6601db280ed90076c203b5601daa8169b4094d20da650253080e974094b20ca5501d288265f4132ea0596d04cb280e574132aa0587602c3300e1580b0a80383e02c1300f1f40f8f407c7601e3a80f1b40b8d40dc6906e34017198078ca03c6401dbf00edf4076dc03b6d01db601ed380f69a05a6d02534836994094c20ca3d0251c8328d4094620596d04cb28264f41326a0587602c330161380b06c0583402c1300f1bc1b8dc03c6706e31837188076ce03b6602da7816d380b69a0da6f06d3583699c1b4c6e624f01d2580e91dba4860da3f0351e8368ec094720da370351a8368cc094620996f04cb382653c0728e0993f0449e8264dc1126a0992f04c93816db0176d00db64025b00160f009afc04d7d026b70135b409ad803b6d06db480ed940b6c203b5d761ac80ed54196a207a7a0253c81e9d8094e205a6a025348129a00b4cc06a65035320129840f4ac07a550651f3708c80b2da0996504cae8265540b0ec0586602c2b0161500b07c0582601e360171800b6d80db6805db2016d800b0980583c01e368371a4078ca05c61025be812de80f6ec04b75025b6812da8096d204b6802db3012d941b6c8e434e025a10329f8094fa05a6e025368169b1d449c03a4a01d230129080947c04a3d02cb68265940925a0992502c3b0161980b09c04836024130160901b6dc04b6a025b3036d880d69c06b4d035370369880d49a06a4502d1e80e8e40b46a03a310449e8224d40b06c04d6f026b681adbc076da06b6b035b481ad9c076ca06b63741b0836d7c1b6b60db5706da98169bc0b4dc05a6d0352f81a978094b604a5306d2901a8fc0947606a370251981a5bc112da06967034b282657c132ae0993f04c9b8124bc0d24e05b4c025a4012d100b68004a380351a0175b00b0a806b6805db200f1b5cc8d203c6502e30b94df80f6f407b76065b9016db80b6da05b6c02db501ada40d6d005b6605db282ed900b6c405b6102db0012d380969a0ca7e721390169b4094d206a650253080e9280949203a460252080e8d80746a0596d04cb28264f41326a0587602c330161380b07c0583c02c1300f5b00b0a803c6d01e3480f194078c204b6d025b4812d94096c203b4e025a680ed1407684e227e01d3d01e9d8074e405a6e01d368169b0074d403a6901d34016998074ca0da6401d3100e984074c003a4601d228128f80747a0596d04cb280e4b41324a0587602c3300e1380906c0382602c1200edb00b06805b5d045ac83ad540b6a203a5d01d2c80e954074a20595d024ac81a554092a20586602c2b0160d80705c05816 15 32767 6 63 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xca1b89b42a6792a9019009006d26c060660060044e4214014003a33243203201cb1c01a11a01a00a80a00a0005000000 0xd6b91c56e01eb680ed740d6aa07a6a03d3300e95a3c4aa0493e035a201a912388b91327c03d3a01a9321a49006a4403d2000f5f00969006b448913e01e9d00d49807a48035224349001128806b4401e3700f1b40d69b1934a8c1a301ad140d6891526d03d3501e99a144ca06a4d03d2501e9180d48a06a448b8a30124fa2a8e003c6c036304409e2044e007a6486ab74095b6266d31236101dae81ad64076aa06b510352e80e9640d4aa03a5102c2e816156104c806b448712a0124900b0491037c03dba43c9721a4790b57c01e3e01b1c2148c006b7c01db840c9f00f4d107260044be0261f2104d90237c839ba4189920a4b804a4c03d1e01249013048fe24c7e11e3e8491f0050f6024 12 4095 5 31 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x818503020213e486ac8cf198a531406280b541212a2c5458083210601ec83d807b00e44994d233e42107638cc815902b005600946128025004028020 0x13d2549f9263f89327a488fd35c9f1aa4909f2784c804a4c01d1e012490130494846f0563582b19e8e8c606b6f035b6812dac0d6ce06b65035a7812d2c0d68e04b430353781a9b80d4db4624fa192750492c074954024701d234ec90de448404a3f0251f0261bc130ce0984f04c238120fc0d06e0982f02c1682609c0b04b3747c03e3a01ad300f690ff344035a04d91f00f8e91c45c035a6434d200f68806b400251c01a8d01126806d6e036b6cdcda66c6c203b5d7f9ac80ed561a6a206a6d0353281a974094b206a55025288161740b0aa03c6f9ca3580f19e708c606b6f9a9b701adac0d6d406b6703db301ad8c0d6c406b4f959a701ad340d4de04a6b0353381298c0749603a470252181a8dc0d46c06a350349b0124b8130de0986704c2780e11c0d07e0583d0341b8160d40905e068270362e01b1500d6a91c24c044aa4b8df00f6e93225c01d2a00e8f00f4712123401d184b4df0156e93025c01d2a00e8f21a4700aa3401d184b8de25a6e006b6c909b401ad921a6c004a6803532022590078dd1c462035a680ed16064dc07a6a03d334349880749c06a4d0249f0160b40b04a03d7e99ab901b1fa628f406c7697a3900f1780d8ba06c5c01e2b00f154078a803c52035ae80ed56584fc03a7a0553b00e9c8074ac03a550352700e9365649804a3e024a70124f81309a0684501c16816094078d806c6401d260125300d8b806c54035aa01a9500749808954024a643cd70076a92527c03d3a00e8f21a4700ba3403d18414d70076a92427c0553a00e8f00f4700aa3486918494de2486e006b6c05db401ad90076c122264909260128f0092480582494abf4a15c80d8fd2747a0363b4991c80d8bc06c5d0362e00f168078ac06c550362a01ad740d6ab2327e0553d02a9da404e406a5e0352e80e9380749a03a4c01d1f012538092980493e04c2681a1140b05a05825 15 32767 6 63 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd079907300e486b1615c1aa64d4c0a90342423d245498594ee75c072f2451b28d58f8893ed248c2c744c307490d061a00340030e058207100038000 0x15f1540749e01605009460049208b928012900114795e230ae89c5704d007afa0ad7a056bb00f5d4078fc03c7d0562f02b176b06fc07b7a03dbb51cdca706bc03b5a999ac80ed60076ad1a352941a8c58d42d869c06b4d035a65acd2ad469369348b41a301ad140d68966342901a0bc8d000d49b6424a02524812922c048c06a4503522012906b628c089440249f0124b80b09a0584502c1e8160d40dad803d6881ab200f582ae6d003b64ab23400f190076d90d36801db201ad800947006a340449a01a8d2ae8dd56462819b700eda8076cd0d362035a701ad340d49a06a450351e80e8e40d46a03a3102c1e8160d40dadf5256e036b6d64dbc156d60ab67ac1b181ad7c076ba06b5baa9ac81ad5c076aa06b53035a88129ac0d4ce04a630352b81a9580d4aa06a3f0251d81a8dc094660695604c3782619c0d0be0585d0342b8161541307e098370241781a09e646b10f350035a6484d20076890d3400252401a9101128806b6d035b281a9b80d4daff24e01d2500e91a1a4840582d02c1281b1f80d8fa06c7c0363b01b1d40d8e80ac720362f4c51680d8ad27452035be81add40d4ec06a75a992f00e968074ac0aa520352702a936a449804a3e024a70124f81309a0684502c168160940f8d407c6601db701ada80d6cc03b6203da701ed340d47a04a390351a8128c40b07a0583503e3781f1ac0f8ce07c63035b781adb40d6ce06b65025b181ad3c0969606b47025a181a99c0d4cc06a6503d27d409380f49603a4a03d2380e9180f48607a420251f8128f80f0de0786704c2782611c0907e0683703c178160b40f04e0582503e2d81ed7c0f6b607b5703da9846d3c2369611b4708da181a97c094b604a530352781a8fc0947606a370251981e17c0f0ae0984f04c238260fc1306e0482f0341381f1b80f8d407c6603e3100edb80f6d407b6601db101ad380d69a06a4d0252481a9140948206a3d01d1c81a8d4074620984d04c228160f40b06a07b5f03dad81ed5c0f6a606a5f0252d81294c0d47e04a3b0351b8128cc0f0be0785704c1f8260dc0905e06827036b781b5b80fada06c6ea723601adbc0d6dc03b6d01db601adac0d6d206b6701db281ad8c0d6c54d361a61b001ed7c0f6b607b5703da981a9bc0d4dc06a6d0352f81296c094a606a3f0251d81a8dc094660696e0343781a1b80b0da0586c034338161940d0c40785f03c2b8260fc1306e0482f03413cc0d620a6a006b4c055a400ed100f68006c7e0363e81b1f0158f406c760363a81b1d00d8bd2f45a0362b4991480d6fa06b750353f01a9f6944bc03a5a01d2b4809480d49c0aa4d03d260128f80929c0493e04c2681a1140b05a0582501d364349a00d4c803a60a292600e9100969006b44a212e00e9500d49803a4801d2243490011289422587e92800e9128a8dd44462035b700eda8076cc06b62869a73f4d340d47a04a390351a8128c40b07a058359f922508d70076a92d27c8691e01ad70096a0ff25c01d244f8900112b80985c 15 32767 6 63 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe239b63b2135b24b11527edfd4bf027818c6a97a4af01579a8998f089d43331e35c45e30b0315041f2c362060307920e041228240048005100028000 0x262d81ed7c0f6b607b5703da982ed3c236960bb4708da181297c094b604a530252781292c0948e04a430251f8128ec0946e04a3303c2f81e15c1309e0984704c1f8260dc0905e0482703e3501f198076dc04b6a025b300ed880f69c07b4d0251e8128e40946a04a3102c1e8160d409ade04d6e026b681f1bafc8d807b6f01db681edac0f6d207b6701db281ed8efa6c207b5f03dad81ed5c0f6a604a6f0253681297c094b604a59025298129440947e04a3b0251b8128cc0f0de0586d03c338161940f0be0785704c1f8260dc0905e0482701e3782f1ac078ce0bc6305db782edb8176d607b6a05db381ed98176c60eb62025a7812d380969a04a6f0253581299c094c603a4b0252480e91c0948604a4101d1b80e8d4130de0986704c2780e11c1307e0583d04c1b8160d40905e04827026b70135b4076ba03b550452e822954092d20496102c2e816154078de0bc6b01e3382f18c116de08b6b045b3822d8c094de04a6b0253381298c0949e03a4b01d2381290c0947e04a3d0251d8128e80946e08a360251a8128cc092df7a16e024b581259c092c604962024a7812534072960394a01ca380e5180928a049430249f8124f4072760393a0249b80e4d80926a03934024998261bc130ce0984f01c238220fc1106e0482f0241381207c0903a0481702c0a82f1bf0e8d60bc67c1a31812dbc096d604b67025b1812d3c0969604b47025a18129befe4dc04a6b0253501299ef84cc04a630253101293ef649c04a4b01d2501291c0748c04a43025215e45380926c0492604c3782619c1309e098470241f8120dc0905e0482d02413816094074980494c8193701a9a80d4cd0d26201d2700e9280748c03a4201d1f0124f80b05a05825ba33f00f9f4158f403c7901e3b00f1c4078cc03c65ac9bf01ede80f6ed4837201db700edb4076d803b6abb9b4dd8da0076cc06b65035b200ed88076c203b6001da700ed280769203b4801da300ed0a526831d34001d368129a40d4ca03a610249f0124b8070da0586502c1e8160d4076b11c350035a6484d200d6890d3400252401a9101128807a4c0563702b1880d4dc03a6a01d3301a989fe49c03a4a01d234349080947c0582d02c1282b5f807afa03d75056b900f1d8078eb7445e0562e82adf80f6f407b76055b94e4d78076b403b568d9a901ed380d69a06b4c055a55ccd26e46900ab46035a281ad100f6840ab4103da001a9340949206a45025208124f80925c0584d02c228160f40b06a0ab6e03db501ed98156c416b5e08dad046d582d6a403b4e01da500ed18076841695e0249f0124b80b07a0583501d260125300925803c6e0563101a9b80f4d407a660353100e9380749403a4601d2100e8f80927c0492e02c1681609407cfc0ae7d01ebf5c15f0078fc03c7d01e3700f1a4158c403c6101dbf01adf40d6f803b7a01dbc80ede0076ec03b7501dba00edcade6e36e370055b701eda80f6cc0ab6201da700ed280768c03b4201d3f01a9f40d4f803a7901d3a80e9c8094e204a7001cbf0225f00927c0492e01c3f0161f4130f80387501c390160f40b06b3637cab1ae434d32ca49006a44044a200e9600f4a006a44869260124b0074dc06a6a0353300e9880f49c03a4a01d2301e9080947c0582d02c1280f1600f8a12134c02c263f08e2c64695f1347d9a4584d12244f967264a212e01a932bc2880492402c125888d2326a16534c7d9a001a912ba28963254b111e0124900b04804b4c8c12801a8f2c24615c134 15 32767 6 63 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x98508ea78d458c058c008a8689c389c0884679bb6eeb65e464c464035ae55946564c4b6c475043ce39e8306626681ca71bc31a851a410fab0d880d4109500025 0x6b6e035b682ad380769403b46055a101a9b40d4ca06a4e07d2101a8f40947206a35025188160f40b06a06c6f0363701b1ac0f8d406c670363301b18f3c8c403b6f07db580ed9c1f6c603b4f01da681a9bc094d606a670253181a93c0d49c06a4d0351f81a8f80747604a3307d1901a538072980492e04c3782619c0d09e0584d034238161141307e038370241781a09c078c807b7401db200e9b00f47804d6c01d320229601f4a80496801db20129a334298039440449e03e4d0076c808a6c0553200ed932e2f80a974044b602a5901302803b6f055b580ed9f386c603b5f01dae822d6c116b403b57045ab00ed54116a608a6f045368229ac0f4d408a6703d33022994114c603a5f01d2e82296c0f4b408a570452b00e954074a808a53cd8b782a5ac152cf99163044af82256c092b208957044a98125473027e0393b01c9be584cc1125e0892b0449382248c130de098670442f816174110ae0585504c1f80e0dc1105e0882704c0f82605c078dfc146b01e33efd18c1f6dfbe36e045b5ef0da81f6cfba366045b1ee4d8b6a4dfb426bd8933eac98f4e49e03a4b01d23e7c90c1147f3423d07d1d8128e41f46f9d235045198128c72a2dc0394601c9b5e44b8130de0986704c2780e11c1107e0583d04c1b8160d41305e098270100a80f1bc078da03c6701e3280f18c076ce03b6601db280ed3c0769c07a6f03d3581e99c0f4c603a4f01d2580e91c0748607a3f0351e81e8ec0947207a370351a81e8cc094620786f03c3380e13c0708e0783f02c1e81e0dc0b06a0982f04c1382edf0096980ba4803522012d300d4780ba3001e3780f1b4078d603c6701e3280edbc076dc03b6d01da780ed3b1e4de0aa6b0553382e98c0749e03a4b01d2380e90f2447e06a3d05d1d8128e72246e06a3505d198128c40729c0986f04c3380e13c0708e0983f02c1e8260dc0b06a0982f04c1380edb0096d003b6401db00128e00d46803b6e01db500ed98096c403b4e0351e80e8e40746a03a3101ca70160f40b06a04e7e0273e80f1f80f8f403c76c7a3900f1b8078da03c6c0763500f1a71c8d003c6601e3280f1900d8c403c610363000edb4076d203b6501db082a9e8094f20aa760253882a998154ca03a4e0352681a9300749203a4501d210129040948003a3e01d1900e5380727c0586d02c328161340708a03c6e03e3500f198158c403c5e08e2d00f1582d8a406a4d01d2480e914094820394e01c9f0161340708a03b6e025b500ed98076c403b4e0553702a9880d47a03a3901d1a80e8c40729c0583d02c1a8139f809cfa0ad7ec62be00f1f8078fa03c7c0363d00f1e40d8f003c7601e3a80f1d0158e403c71c5a3800f1b80f8d403c660563100edf4076f203b7501db882a9f8174fa0aa6e0253482a988094c206a4d01d2480e914094820394e01c9f0161f40b0ea0584d01c2280f1bc078d603c6701e3181adbc176dc06b6b035b501ad9c0f6cc06b63035b100ed3c0769c06a6f035370129ac0d4ce04a6305d3100e92c0749403a4701d2300e90c0746e03a3601d1a8261bc130ce0384f01c2381a0fc0b07a0683702c1a8120bc0d04e03c6f01e3700f1af268d403c6701e3300f18f208c403b6f01db580ed9c076c78d26f05d35e2899c174c603a4fc492680e92c0749203a4701d2280e90c0948203a3f01d1d80e8dc074660394e01c9f0261bc130ce0384f02c2680e11c0708a0383f01c1b8260bc1304e0ad7e01ebe80f5d415ae403c7601e3a82f178158ba04b4d025a4812d14096820aa7e0253d01e9d8094e40ba5e01d2d00e958094a407a4e0252681e9300949404a490252402a9180948a0ea4402521012904094800b95e0249b0124980b09a0584502416816094096980ea3c0251802edf3026b804b4c0252403a9100969803d7d056bd02b5d807aea03c7e01e3e82b178158ba04b4d025a5012d240969186346025a283ad10096838227e0253d01e9d8094e40ba5e01d2d00e958094a58524e0252683a9300949404a49025246109180948a0ea4402521012904094800b95e0249b0124980b09a0584502416816097028d003c6401db6012da0076c804b600251c03a8d01d4680bc6ec0a31012db8076d403b66025b102ed381d69a04a4d025228128f40947204a35025188160f40b06a04d6f026b70135b4176de0ab6b055b3e08d8c176be03b5d075ade00d64176ae03b55075a983ad44094d604a690253381298c094c204a570252a8128fc0947604a3702519de84f8130de0986704c2f816174130ae0585504c1f8260dc0905e04827 16 65535 6 63 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x86e483cc79a9729c682a5f245e825cc75b074fed446e3f543ec233ad31882f882f802f802c8c207120011e471cc612a912410f4c0d090c820c800c800a88002a 0x235bc11adc08d6d055b583eda4076ce0fb6307db080ed5c076abb726f0553582a99f604c60fa5f0352e83e96c094b20fa570352a83e94c094a20fa3f01d1d80e8dc1f4660986f04c3382617c0b0ba0985702c2a8260fc0706e0982f04c1380f198076dc03a49d312081a8f40947206a350251881e5b80b07a058350440a80f1bc078ce07c6303db381ed980f6ca07b4fde9a701ed340f4de07a6b03d3381e98f5249e03a4b01d23e9490c0f47e06a3d03d1d8128e40f46e06a3503d198128c40f2dc0793603c3781e19c1309e0384703c1f8160f40f0740783703c1b0160d40b0680982f04c138220540f8b603b5f03dad81ed4c0769e0fb4b01da383ed0c0f4be07a5b03d2b81e94c2349e11a4b08d2384690c1f47e03a3b01d1b83e8cc0f0be0785704c2782611c1307e0383704c1782609c0fade07d6e03eb681f1bb768d803b6f01db680ed7c0f6b607b5903da983ed440f4de06a6d03d358129a40f4ce06a6503d318129840f4be07a5b03d2b81e94c1f47e03a3b01d1b83e8cc0f2dc0396c03caf01e1bc0b0da0786702c3281e17c0f0ae0983f01c1b8260bc1304e0d81501e3782b1ac078ce08b6f07db7022db41169e0ab4e045a6ed89bc154d60aa67d7931ea093c0749603a47d21218228fc0d47a08a3b0251c8228dc0d46a08a33025188224d8130de0986704c2780e11c1107e0583d0441b8160d41305e09827035a60224d00dad804d68026b201b580094b006a54044b201adb0096d004b64035b00128e00d468089640273f0139f4078dbb846901e3283b1876e6fc07b7a03dbb6d8dc80d6dc0eb6d035b603ada8116d208b68075b303ed941f6c806b62045b081ad80154f404a790553b0129c4154cc0aa650752768c9080d47a04a390351a8128c7362fc0e966044b200e5180726c0492e02c368161940b07a0583509c0a82b1f80f8f407c760563902adf8096fa04b75025b9012d340969204b45025a082a9d8094ea0ba5e01d2d00e958094a408a4e025268229300949404a490252403e9180948a0fa44025210129040948004a3e0251e82a5f8072ac039460249f012498112480584d02c228120b4090540482602c128260900a02a0ab6e03db501ed98156c416b5e08dad046d582d6a406a3d0251c81a8d4094620a96e0b4af00e5180726c0492e02c1e8160d42702a06b4c0449a0139f809cfa0ad7ed9abe00f1f4158f203c75d923882adf81f6fa0fb7c035bd022de40d6f006b76055ba81add0156e408b71045b802adb80f6d407b66055b102a9f81d4fa0aa6e0253482a988094c206a3d0251c81a8d4094620a97e044be02a5b80728c03936024970161f40b0ea0583d02c1a84e054096d006b64035360129a00d4c804a60d712600e9100969006b44d692e00e9500d49804a48035220129035c8ddad462025a6812924094839a16e01ca302e4d80925c0584d02c22810057608fc07c7a03e3b6bd1c8096fa04b7a055bb012dd4176bc04b52025a6812d240968a04b410753f0129f4174bc04a5dd612e00e968074ac04a5501d2a0129481149c04a4d045260129280949204a4807d230129141f48804a42025208129000947c04a3dcc8bf00e5580728c0493e024970124b00b09a05845024168160940602a04b44035a6012d200968806b400251c01a8d00b06806b4c025a4012d100d68004a380351a6a95e807aec0fc7ed4a3d03f1db508e40bb7e055bd02add81d6e403b5e025ae812d380969a04b4c0753f02e9c8074b403a5901d2b0129441749404a490252403a9180d48a06a440252080e8d80746b9817e01cab00e5181726c08934024970161340b08a0583d02c1a83e0540d489a645c025a401ad13444f807a74035260129200d48804a40044920161101304804b48035a26849f0154e806a4c0252401a9100948009824035b603ed93446f1a1370055b6022da0156c806b60cb8be0225b01f8fda547a07e3b6911cb466fc04b72025ae80ed68076ac03b55025a6812d280969204b4807da3012d141f689a027e0253d02a9d8094e403a5e0252e8229380949a06a4c01d1f00e8f72c2fc0395601ca30124f80924c0892402c268161140905a0482a02413016094130480f815 16 65535 6 63 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb54f5b3e987d3009da33b02548ca809501184a30042108400f259e403c806e2cc8517862f005818ad0d580ab005600a6193269e6026d8269c4a08025 0x7a6f7c89b407a6b01e9a407a6701e99407a637c498405a5f02696c09a5701694c07a4f01e92c07a4701e90c0796f7bc5b40796b01e5a40796701e594079637b45840595f02656c0995701654c0794f01e52c0794701e50dea12f79c4ade512777c48c0786e0161780784e0171b805c6600f18807c5e00f17407a5a00e96403a5600e94403a4600e9140394d0125240e94500e50403b5d01ed6807b5600ed5405a6e01699805a6200e97803a5d01e8f807a3d03a4b40492903a494049210171b805c6601718804c5e01317403a4d76c92403a4503a9040795a012564079560125440794601e5140e92e74048804a5d01296807a56012955d623e0128c80596e0165980496201e5780495d7644f80393a00e4d8049320124b80492d0169b805a6a01699805a6275c97807a5a01e9580ea520128f804a3d03a579d615200e4e80493900e4d80493100e4980392500e8f804a3d00e8d403a320165b80396a016598039627505780395a01e5580395200e4d8039350124b80392d00edb805b6a00eda40db6800ed9805b6200ed8405b6000ed7807b5a00ed59d235200e8f803a3d00e4f80e93d00e4b80392900e4880492100e0f80883c74097804a520128f403a3a00e8d804a350165b80496d0165b00496a016598049650365900496273c5780495a01e5580495203a4f80493d00e4b80392d01697c05a5b01695c05a5377493c07a4b01e91ddc24301657c0595b01655c0595376853c0794b01e51dd81437544bdd312b74449dce12301f1a807c6600edb807b4e01ed340fa497249040ca3d0128e40ca350128c40796e012da807b6604ed3804b4201e9b9cb24e00e92803a4601290804a3e0128f40796e01e99007a447180900585c03edb1c63600329b004a600165b00496003f1f1c9470032df004b707209f004a7801e9d004a7071c9b007a640224900587c71409007b6f03edb407b6b01eda407b6701ed9407b63730d8407b5f01ed6c07b5701ed4c07a6f0329b407a6b01e9a407a6701e99407a6372898407a5f01e96c07a5701e94c13a3f03e8ec0fa377108cc0796e01e5780786e0161b25636f00edb407b6b6f0da407b6700ed9655363930d864a35f01ed6c07b57924d4e4226f8f09b407a6b0129a407a6752c996382630129862f25f01e96c07a578ac94e2523f8788ee182377f88cdf316e7cc5780986f7781b80586d7341b007867016195c306202617c078570260fc098370260bc0982701805403d7e00f5f403d7502b5c80ac7e03f1f40fc7c01f1d80ac7501f1d00ac7200edd803b7500ed780ab5d022d380ab4d022d31aa25d00e9553924d0129240fa450129040aa3d0128e40ea350128c40a97e00e5580394602a4d80893402e4b80584d0161140583d0160d40f81503f1f003d7d02b5e803d7600f5d40fc7e03f1f40fc7c01f1e807c7603f1d40fc7400edf803b7d00ed780ab5d022d3807b4d01ed313824d0129240fa450129040ea3d0128e40ea350128c59c17e00e558039467004d80893402e4b80584d0161140583d0160d40f815 15 32767 6 63 11 2047 22 4194303
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xaff694aa502940a502883a2027459c067009619aac5a412124608d903600990260098020188002000686190448711043c20e043410d0000d 0x85d1f803c7d00f1f1a547900f1d6164728551c613470840df804b7d83cdf004b79012dd404b72012dc404b70830db804b62012d3403b4a00ed1804b4582c9f804a7d8209f004a7a0129e404a7801e9d804a7501e9d004a720129c404a708149b804a6d7fc9b004a6a01e99804a6501e99004a6203a93804a4d00e8f803a3d7d05f9f416e0124980892477c1f80587d7381f0058757101c80482d0120a8048260160940982401c05407b6a01ed9808b5a022d5807a3e01e8f5fb1397d84c40585d016155fb3707e85f00797401ede1f837002ad6008b500260f00a9547d8dc1f516c01e5900895c02a5500981401e9bc07a6b01e9a407a6701e98dfd26101e97c07a5b01e95c07a5302293c08a4b02291c08a4301e5bc0796b01e59c0796301e57c0795b01e55c0795302253c0894b02251c089437f04bdf912b7dc49df412301e1bc0786e01e19c0786201e17c0785702213c0584d02211c058450260bc0982702607c098170171b809c6600f18807c5e0269a803a6601e96803a5600e91803a4500e5340494903a5140394100e4a5e4121026da809b6601ed6807b5600e9b809a6601698803a5e01e8f807a3d7a44e5e313103a4b40492903a494049210161b80785e0169b00da640131b809c6601718804c5e00e935f024900e9140ea410265a80996601e5680795601e5180794503a4b9e21220129a809a6601296807a567ac8f804a320165b8099660125880795e7b84f80393a00e4d8049320124b80492d7b09f007a7801e9d00ea7003a5f1eb17000edf1e93707a05f00397801e5d00397000e98003b7c01ede003b74798dc00db68016d800883c0365900d96401e4d00d964013181e437c78cdc1e227c0129c1e117c0125e0079740125c00596c036591e015c01e55008814 14 16383 6 63 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7bb046c103040ac56a437abdc49662d68c5a0111644010c13a24b4d2d00b4028148c52300881143850012083840e003800c083000b0400b 0x3c7e00f1f403c7c00f1e403c758911c803c718891c004b7d012de404b75012dc403b4e012d3403b4500ed0a2127e00e9f62027c00e9e803a7900e9e007a7600e9d407a7400e9c803a7100e9c21f26e00e9a807a6600e98803a4600e91404a3e00e8f5f917e7e45b9e707e0161f5d307c0161d40f87200e0b40582503e05403b7c7e05f00893c7981f00f8700160f003b6e00ed3803b4a00ed1803b4200e93803a4900e90804a4101a8f404a3901a8d404a317e05ba1c13e86c0f80583d0160f00583503e0c80f81503adf00893c7481f003c7e00f1f403c7c01f1e803c7901f1e003c7600f1d403c748751c803c718691c003c6e01f1a803c6686518803b7d00ede403b7500edc403b4e00ed3406a7d0129e406a750129c403a4e03a93403a3e00e8e403a320128c5f717e7dc5b80394e022531e507e0161f5d107c0161d40f87200e1380584d0261300384500e1080f8156995f21237c012dc004a7801e9d007a64022491e407c03e1c003c7c844df004b700129e007a7401e99007a447d85f00892478c1f1c907000ed6003b54012d2006b448049f007a7401a93004a4801a91004a4002249009824834db804b62012d3404b4a850d1804b450129b404a6a01e99804a6501293404a4a01e91804a4501a91003a3e00e8f5f616e0124980482a0120980901501a8d004d7c848df2113700129e007a7401e990089247881f00c8700135b806b5e00ed7403b5501ad4804a6a01e99806a5601295406a3e0128f40482a01209a0e57c00edf20d37001e991d007c0135f00895c7841f1c80700161700585c0135b803b5d01ad6403b5501ad4404a5d00e96404a5500e9460a05e0161740585c0161560905281c950049248195f1f516c022571cf07c80c950049240131b20456e8095b5a2369804d8404a69012985f516e800579e006e71c18808015 14 16383 6 63 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4013746233420984010021b923700679ac81d8e0b1c06380c509784a624488e91011439a22308e5e0cb8115c52a8425c03e307c00a9411100478002 0x12db807b6a01ed9804b6201ad3806b4d01a93406a4501a8f403a3901a8d403a310160f40c83a8f80d8058350160d004d6f0135ba4036f01edac07b678fcd8c06b5f00ed7406b5b8f4d6406b5700ed5406b5301ad4404a6b01e9a806a6701a99804a6301a95c06a5601a95406a3f01a8f804a3b01a8dc04a3383c8c80986f01e19c0685f016174068570161540983f0260dc0482f01a09c04b50012d200eb448e897003a5401a93003a4803a91004a4002f1f23a47002edf007b7800edd006b707b81f1cb07002f1f407c7901f1d63b471012df404b7a012de404b7801edd804b7501edd004b6a01ed9a2734e012d0807a7e0129f406a7c01e9ba3924e00e92803a4601290804a3e0128f40797e01e5b80787e0261f5ed07c01e1d4078727281c00482d0160940881501eda807b6603ad3a0e3428dc93803a4a00e91a312420128f80796e0160b4058250360563346800f19003b6c8c4da00fb6401ad820d2400135923225401249003c7c8cd1c00bb7c01ede003b748c4dc004b6c0224d1db07c01f5f80ed7d8d95f004d6e0135b403b7d01ede403b758d4dc63436d01ed9403b5d8c0d6403b5503ad4404a7901a9d404a7101e9a804a6901e99804a6101e95807a5503a8fa0c23201e5f80796e01e1f80587d7681f00587501e1c80585d0161540d815012d422d25c00e9500ea4c00e9200ea4401290003c7c8b51c00bb7c01ede003b7403adc1d907c00f1f407c7900f1d62e471012df404b79012dd404b6d012da807b66012d962634e012d0807a7e0129f40ea7c01e9b804a6d8b093803a4a00e91804a420128f804a3d01e5f80796e01e1f80587d7601f00587501e1c80482d0160940d81501317006b4c012d2004b4401ad0004a3801a8d006d7c7b01f01387003b5f1d707c01ede007b7401a9f1eb07c04e1c00ea7c7581f003c7d6a51e403c758a91c62937e02edf40bb7c01ede806b7901ade007b7602edd407b7403adc806b7101adc22836e01eda807b6603ad8804b4e012d340ea7e01a9f406a7c0129e406a7589c9c804a710129c00ea6e89898803a4a01292403a4601290403a3600e8d5fc17e7f05b9ea07e0161f5d507c0161d4138720160f40583504e05403c7c00e9e007a747ec5f1e907c03e1c004b4d012d1403a6a01e99a2324600e91404a3e00e8f5fb16e03e05403d7c7e85f1e807c03e1c003d6e00ed7403b5900ed5403b5101297404a5901295404a5100e8f803a327e85b80585d0161540f81503f5f1d407c 15 32767 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xca15910f1c1e380c7018622ad84b6984c8e495c0237c16c8cd121a2033c26780c7213f4250b384850808e48f891f003e007a08c4c06c80c040c30006 0xed5004b4801ad125b27c02a9d006a4c01292006a440129000982401e9d004a6802a99004d6c7d45d0089540135b65b369684d8404a69012985f51669685599713e00f1b65e46900f195a4461974df804b72012db404b69012d9404b61012d3403b4a00ed1804b459709f804a7d9649f004a7a01e9d804a7502a9d004a720229b804a6d0229b004a6a0129a404a6802a99804a6502a99004a6201298404a6003a93804a4d00e8f803a3d7d05d9f41666585380586d0161940482d0120a804826016094098249c4dbc0ab6b02ad9e6f363022d7c03b5d02ad6e6e35902ad5c03b55022d4db93519ac9bc0aa6b02a99e6926302297d5425d02a96c04a5902a95e6725502294c04a5198c8fe6123b97c8de582337cc599f31566544f80986f02619c0885f016174098570161540983f0260dc0982f02609c07d7e00f5f5bd57c01f5b807b7a00ede407b7800edd803b7500edd003b7101eda803b6600ed5803b559209f407a7901e9d40ba7100e97404a5903a95403a5100e8e61723101e5f80796e01e1f80987d7c81f00787501e1c80f87000e1740585502205403c7d01f1e807c7901f1e007c7600f1d407c7401f1a807c6600edf803b7d00edf003b6e01ed3807b4d91c9f407a7901e9d63b2718909261624103a8f404a3903a8d404a3101e5f9fd17c01e5b80787e0261f5f107c01e1d4078727301c00583d0160d408815914d7004b4c94c92006a449408d004b5094cd3004b4000e96004a5001a91003c5801f14004b4c85094006a3c93c8c00894c0261325023c02609004b4893cd120127c9389923a25c01a9300892402609003c6f01f1ac07c6a00f19c07c6600edbc03b6e01ed3c07b4e01ed363526f01e9ac07a678b898e2a24f00e92e2224900e91e1524384c9065423f01a8f65223b0128e65123701a8d64d2330128c5fd16e0261bc0786702613c038470260fc0583d0260dc058350260bc0982702805407c6a00f19803b4e01a8f404a3901a8d404a3101e5b80583d0160d40d81501f5f803d7d92d5f007d6e00f5b403b7900edd403b7101eda803b6900ed9803b6100ed5803b559009f404a7901e9d404a718d09b407a6500e97404a5903a95403a5101e5f80796e01e1f80587d7741f00587501e1c80986d01e1940385d0161540d81500f1f407c7900f1d403c6d01f1a807c6600f19407b7e03edf40fb7c00edb803b6d01ed3807b4d8fc9f404a7901e9d404a7103a8f404a3903a8d404a3101e5f80796e01e1f80587d7701f00587501e1c80583d0160d40d81501b5b003d6891159003d60918da003b6401296006a548488c24546800f19003b6c012da00fb6401ad82112400128e006a340161724647c9151c24437c01ede003b74012dc004b6c01ed90089347c01f00c8700160d004d7e0135f404d7c0135ba4837d01ede407b7591cdc403b5d90cd6403b5503ad4407a7a0129e407a7801e9d806a7501a9d004a7101e9a807a6601e95807a5503a8fa1023201e5f80796e01e1f80987d7bc1f00787501e1c80c870016174058550220540585c01b5b003d6890559003d6001296006a5401adb004b6803ed9006b600128e006a34 15 32767 6 63 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9245908790418d0d83e57ed47e817e027e007d437797705d62b758e758814fe346e4468145063b67394830252c102324218621022082166915c20ba90b02002c 0x1a9327f24802291007a4002253004b4803ad1006a4c02a92008a444349000894401205008a6e0229b4ff24e0128f808966022538049260124900582d0560aa7c0260160940582400f1be7e46b00f19e7d463012dbc04b6b012d9c04b63012d3c03b4b00ed1c08a6f0229b808a6b01e9a808a6701e99808a639ec98808a4f01a93803a3f00e8f8089660225380493e0124b80986f02619c0984f00e11c0483f0120dc0882f0160b40882701609403c6e00f1b403c659e118803b6600ed9403b4e9e0d3404a4d00e91404a3d0128e404a350128c40593d0164e4059350164c40983d0260d6762349d893004a3c9d8d6803b560164c403c6d9e11a803c6600f19403b6e00edb403b4e9e0d3404a3d0128e804a390128e2772360128d6752340128c4059410164f4059390164d4059310260f40983500ed7e7935b00ed5e7435301297c04a5b01295c04a530128fc03a3b00e8dc0595f01656c0595701654c0593f00e4dc0593300e4bc0492701248c0985f02615c0983f00e0dc0482f01209c0581f01605c03c6faa91ac03c67a8918c04b6fa70db804b6b012d9c04b63012d8804b4f012d3403b4b00ed2803b4700ed1804b450129be8526e0129ac04a6a01299e8126601298c04a6201293e8024e01293403a3f00e8f803a3d9605bdfe16767c53c039470124fc049370124bc0492d01249e7a1253681bca306723813c038470120fc048370120bc0482d0120a804827012098058259cc0901101702b5f803d7d0235b803d6d0235b007b7a00ede403b7600edc40ab6a00eda40ab6800ed9803b6500ed9003b6100ed5803b559b49f40aa755649b404a6902a99404a6100e97404a5903a95403a5101e5d80796600e5580895400e4f80987d0261d40586d0161940385d0161540ac6800f1f407c7a01f1d803c7500f1b40ac6a02b1a40ac6802b19803c6500f19003b7e00edf403b6e00edb403b6c01ed3807b4d5609b404a6902a99404a6103a8f404a3903a8d404a3101e5d80796667053a701360224d00586d0161940583d0160d403c6f02b1b803c6702b18c0ac6200ed9c03b66022d3c08b4e022d340aa6f02a9ac0aa6702a98e6624f00e92c03a4797890c0aa3f01a8f40aa3b0128e40aa3701a8d40aa330128c40986f02619c0984f00e11c0983f0160f4098370160d40982f02609c04d64012df008b6c02ada00ab64012d800893c0135f804d7d0135b804d6d0135b26d37d02add403b6d02ada403b656d8d8403b5d9b0d6403b5503ad4407a7a0129e407a760129c40aa6a0129a404a6802a99806a6501a99004a6101e95807a5503a8fa5d23201e5d80796603a5580895466c4f80586d0161940585d01615403c6c6b518008b6c02ada00ab6401ad819a14c0224f003c6d02b1a403c656bd18404b7d012de807b76012dd404b6d012da804b69012da00ab66012d940ab64990d3804b4202a9f804a7d0229b804a6d01a9b26a24e00e92803a4601290804a3e0128f40797601e5999914e012498089240161b4058650120b40582502adb804b6a012d980ab6201ad3806b4d01a9b80aa6201a93406a4501a8f403a3901a8d403a310160f4058350135bc04d6d01adbc03b6d01adac06b6901ad9c03b6501ad8e6836102ad7c0ab5b02ad5c0ab5301a9bc06a6e01a9b406a5f01a97804a5b01294c0aa5201a8fc04a3b01a8dc04a3301a1bc0586d01a19c0586502617c098570260fc098370120bc0682701ad3004b48012d1006b400128e006a3401b5b00895401ada00ab6400f1b66646900f195a8461994df807b7a01edd80eb72022db80bb6d022db00ab6a01ada406b6802ad980bb6502ad9008b6201ad8406b60012d3804b4d03a9fa6427201a9b404a6901a99404a6100e92804a4900e91804a4100e8d803a357f05d9fc1666605380586d0161940583d0160d403d6c02255003c6d00f1a403c6500f18404b6d012da404b65012d8403b4e012d3403b4500ed0a6227e00e9e807a7600e9c808a6e00e9b408a6c00e9a803a6900e9a00aa6600e9940aa6400e98803a6100e98003a4600e91404a3e00e8f5f91767e45980394e00e498089240161b40586500e0b40582500edb00893400f1f807c7a00f1da6047200f1b803c6d00f1b00ac6a00f1a40ac6800f19803c6500f19008c6200f18408c6000edb403b6900ed9403b6100ed3803b4d01a9b404a6901a99404a6100e9380ea4d00e8f803a3900e8c804a317dc5d9f716600e5380894c00e4f80586d0161940384e0161340984c00e11403842 16 65535 6 63 11 2047 22 4194303
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb900b30c9d2c9b839b80968a92099200920092008b0e8b00880687817f907f017d047c817b037b00790479007881778277015ab948253f12388d18c0012f0002 0x135a804d660131b804c6d01a96406a51a7892406a4101a5340e94501a1340c8450135bc04d6e0135b403b6fa84dac03b67a80d8c03b5f00ed769f35b00ed5c03b5501ad4c04a6f0129ac04a6a01299c07a6601298c04a57a7495804a550128fc06a3e0128f65d16f83059c0695f03a55da313f00e4dc0492f01249cdc06f29c19c0685f03215c9003f00e0dc0482f0120a80482701209813817a5d1c003c6c02ed9003c6d00f1940bb6602ed9403b4ea5cd3404a390128c5a213da684d69747800f1d29146800f19003b6c012da003b600128e28f23400f1b69346a00f19803c6500edb404b6a00ed3a9734d0128e804a39a588d804a316844f695135a4d1c003c6c01b18003b78012dc003b6401a8d003c6ea4518803b6a00ed9804b6200ed3806b4d01293403a450128f403a3900e8d40893d0224d40583d0160d406b5801b1a00bb7c00edb28f2340124928d57c8005d0089640139f25a17c0225728b06ca244928857c0161900585c0135bc04d6e0135b403b6fa6cdae9936900ed9e98363a50d8403b5f00ed769235ba40d6403b5700ed568e35301ad4404a6f0129ac04a6901299c04a6301298404a5f01297404a5b00e96404a5701295403a5300e94404a3f00e8ec03a379705be5916d81459dff165a3057c0895da2855c089556804fc039370124bc0492736c1bca4067a1c17c0585da1815c0585523c0fc038370120bc0482704805c04c5b00ed7c07b5b00ed5c07b5300ed3c11b4b00ed1c11b4301297c04a5b01295c04a5301293c04a4b01291c04a430128fc03a3b00e8dc0795f01e55c0a94f02a51c0a93f00e4dc0492f01249c0785f01e15c0d84f03611c0d83f00e0dc0482f01209c0a81701f1a803c6600edb804b6a00ed8803b4e01ad3406a6e01298804a4d00e91404a3d00e8e403a350224f4089350160f40583501f5b803c6d00f19407b6e02edb403b4e01ed3407a6e00e98804a390128c40a93d02a4d404d6f0135b804d6d01f1ba8446c00edbc03b6d01edac06b6900ed9c03b6501ed8e8336100ed7c07b5b01ed6403b5701ed4e823510129bc07a6e0129b403a6b00e9a404a6701299404a6301298803a6100e98004a5f01e97804a5b01296404a5701294c04a5201294404a3f00e8ec03a3701e5bc0896d01e59c0796501e57c0a95d01e55c0795502a4fc039370124bc0492701e1bc0586d01e19c0586501e17c078570360fc038370120bc0482702a05c03c6f00f1ac03c6700f18c06b6f02edb806b6b01ada806b6701ed9806b6301ad8804a6f01a9b804a6b01299c04a6301298803a4b00e92803a4900e91c03a4600e8dc03a3600e8d40e96f03a59c0394f00e51c0693f01a4f4069370224d40492f01249c0c86f03219c0384f00e11c0683f0160f4068370160d40482f01209c0c81701249005824 16 65535 7 127 11 2047 22 4194303
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xab819d798fb7862679b26bf76b426b406ac26a426a015bf951a94a5d431d353833c530cc2fc42e071fba1e061c861c0216d5158514841288047902c601460005 0x585c00f5bc03d6e00f5b403b6f00edb403b6b00ed9c03b6500ed8c03b5f00ed7403b5b00ed6403b5700ed5403b5300ed4404a6f0129ac04a6901299c04a6301298404a5f01297404a5b01296404a5701295404a5301294403a3f00e8f803a3700e8cc03a329885be1f167b0457c0895db0055c0895500e4fc039370124bc049273881bcb3067afc17c0585daf815c0585500e0fc038370120bc0482703e05c03d6f00f5b803d6d00edbc03b6d00edac03b6900ed9c03b6500ed8c03b6100ed7c03b5d00ed6c03b5700ed5403b530129bc04a6d0129ac04a6901299c04a6501298c04a6101297c04a5b01296404a5701294c04a5100e8fc03a3700e8cc0796f0225b40796701e5940795f01e55c0393f00e4dc0492f01249c0786f0161b4078670161940785f01e15c0383f00e0dc0482f01209c0a81700f1bc03c6b00f19c03c63012dbc04b6b012d9c04b6300ed3c03b4700ed0c08a6f0229b808a6b01e9a808a6701e99808a6303e98803a4700e91804a3f0128f80896e00e5180493e00e4b80986f02619c0384f00e11c0483f0120dc0882f0160b4088270160940881500f1bc03c6b00f19c03c63012dbc04b6b012d9c04b6300ed3c03b4e012d3403b4700ed1403b4300ed0803a6faf49b803a6b00e9a803a67af099803a6300e98803a4700e91803a4500e8fc04a3e00e8f66116f87859c0394f00e51c0493f0124dc0392f00e4b403927aec494e106f2c819c0384f00e11c0483f0120dc0382f00e0b4038270160940f81700f1bc03c6d00f1ac03c6700f19403c6300ed9c03b6600ed9403b4f00ed3803b4b00ed2803b4700ed1803b4300ed0806a6f01a9b404a6b01a99c06a6501298c03a4f00e92c03a4301a8fc06a3d0128ec04a3901a8dc06a350128cc04a3101e5bc0796700e53c0394701e4fc0793d01e4dc089350124bc0692701e1bc0786700e13c0384701e0fc0583d01e0dc058350120bc0682702a05c0eb7c0225100893cadc1300cb7c0161100583c00f1bc03c6d00f1ac03c6700f19403c6300edbc03b6e00edb403b4f00ed3803b4b00ed2803b4700ed1803b4300ed0806a6f01a9b404a6b01a99c06a6501298c03a4f00e93803a4b00e90c03a4201a8fc06a3d0128ec04a3901a8dc06a350128cc04a319805be1916700e53c03947ae04fc0893dad84dc089350124bc069273801bcb006700e13c03847ad40fc0583dad00dc058350120bc0682703e05c08c6f03b1b808c6b01f1a808c6701f19808c6302318803b6f00edac03b6700ed8c03b4f00ed3406a6f0129ac06a6701298c06a4f01a93403a3f00e8ec03a330225b80896600e5180393e00e4d80492e01a4980986f02619c0884f016134088470161140383f00e0dc0482f01a09c0881503ad7c08b5b03ad5c08b5300e97c03a5b00e95c03a5300e8fc03a3700e8cc0695f01256c0695701254c0693f01a4dc0493300e4bc0392b00e48cdf05f2bc15c0883f03a0dc0382f00e09c0481f01a05c05b5f016d6c05b57016d4c03a5f00e96c03a5700e94c03a3f00e8dc03a3301a57c0495b01a55c049530164fc059370124cc0392f00e4ac0392302617c098570160fc0583700e0bc0382701207c0681700f1bc03c6e00f1aeb946a00f19c03c6600f18eb346200edbc03b6b00ed9c03b6300ed3c03b4e00ed3406a6f0129ac06a6701298c03a4f00e93a8024d00e8fc03a3e00e8ec03a3900e8cc03a320128c65f16f86059c0394f00e53ab214dac45300394700e5140394200e4fc039370124bc069273781bcae06700e13c0384e016136b004c00e11c0384500e1080383f00e0dc0482f01a09c0f81700f15004b4c01e9d006a3c0128c003b6e012d8803b4a00ed1804a6a01e99803a4e01293406a3e0128f40482a01209803c7c00f1d29135c012d329a27c01e9d00aa4c01292008a440129000982400f5f803d7d00f5d6a957200f1d803c7500f17aa945da84df804b72012d7403b5a00ed5803b5500ed5004b4d012d2804b49012d22ae346012d16ad344012d069b27e0129f69927c0129e807a760129d407a740129c803a5e01297407a4e01293406a4c01292804a49012922ac2460129169024401290804a4101290003a3e00e8f5a514daac5140492d9f84940584d0161140482d0120a80482601609679024a9cd129727c01e9d29125401e91278024a9cd7004b4ca589f006a3c0128c27702401a91276024a9d1a803c6600edb803b6201ad3403b4a00ed1803b45a3c9b804a6200e93804a4d01a8f804a3d0124b40e9250120b40482a012098058259d40900bb7ca44d7004b4c01292006a4400f1f003c7401ed7004b4ca549f00aa7403a93004a4802291004a400224900982400f5f6a957a00f5d803d7500f1f803c7d00f17aa945da80df804b72012d7403b5a00ed5803b55012d3404b4a012d2404b48aa0d1804b45a98d1004b41a609f804a7da509f004a7a01e9d804a75a089d004a7200e97804a5da9493804a4d01a93004a4a01292404a48a9091804a45a0c91004a4201290404a4000e8f803a3d690536a31450124b67d125016134058450120b40482a012098058259d009003c7c00f1b00bb6401e9d006a3c0128c003c6400edb003b6401e9d004a3801a8d003c6c00ed929e26401a93006a3c 16 65535 6 63 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd00bd00b910aa7ba887a841a840a4ce9b668e748d448c447dfa7cc47bc47a856d365f77579f4c6d3cbf3c0231e930852ec721f4176a0e64017400c200810002 0x2f1b403c6a00f19803c6500edb803b6d00ed3404b4a0128e804a39b788d804a316b44f6dd1350160f40583500f1bc0bc6e02f1ac03c6702f18edc46202edbc0bb6e02edac03b6a00ed9c03b6602ed8c06b62012d3c04b4e012d3404a6f0129ac04a6701293c03a4b01292403a4701290c04a410128fc03a3d0128ec04a3900e8dc03a350128cc04a319a85be2c16702e53dac14d00e51c0b94502e4fc0893d02e4dc089350124bc049273a81bcbc06702e13c9404d00e11c0b84502e0fc0583d02e0dc058350120bc0482705005c04b4803ad1006a4c03e92008a44434900089440124910326eb64956d825402293808a4d0128f80896e00e5180493e012498049240160b4058250220540bc6f02b1ac0ac67b6918c04b6f012dac04b67012d3c04b4b012d1c04b430229bc06a6e02293c08a4e02292c03a4a02291c03a4602290ed72420128fc04a3e0225b8089460124f80492e0261bc0986702613c098470120fc048370220bc0582d02209c058250220540bc6fbad1ac0bc67b9d18c04b6f012db404b6b012da804b67b84d9804b65012d3ec434e012d2c04b47012d0c04b420129bedf26e0129b404a4fb6c93804a4b00e92804a4700e91804a4301290804a3f0128f804a3d9a45be2b1676ac53c0b9470124fc049370124bc0492d01249ed61253a41bcbb06724c13c0b8470120fc048370120bc0482d01209c0582504c05c07c7401292006a400128f006b4c02ad2008b4401ad0003d7e00f5f403d75b455c80bc7e02f1f40bc7c01f1e807c7602f1d407c74b251c803c5e01317403b7600edd403b5eb44d7406b4eb24d3406b4c012d2804b49012d2004b4602ed1404b4401ad0807b4101ad02c727e02e9c803a5a00e96403a5601294403a4600e91406a3d02e8e804a390128e2d423601a8d406a340128c5aa15d00e5553914d02e515a913db4c4d49205d00e1540584d0161140583d0160d40bd7c01f5d004c5401ed500bc7c01292006a400128f006b4c02ed2008b4401ad000894c00f5f6d157a00f5d803d7502f1f80bc7d02f1f007c7a01f1d80bc7502f1d2a547200f17804c5d00edf803b7d00ed7ad135d01ad3807b4d01ad3004b4a012d2404b48012d180bb45012d1006b42a94d0406b40b189f80ba7200e96803a5900e95804a5100e91803a4501a8f40ba3a0128e404a38b408d806a3501a8d004a314e05340b9456a04f6cf135016134058450160f40583501b5bc06d6e01b5b403b6f02edac0bb6900ed9c0bb6302ed8403b5f00ed740bb5b012d6403b5700ed5404b53012d4406a6f01a9b404a6b01a99c06a6501298c03a5f00e97404a5b01296406a5700e95404a5301294403a3b00e8dc04a339945be2816702e57c0895d02e55c0895502e4fc039370124bc069273941bcb906702e17c0585d02e15c0585502e0fc038370120bc0682704e05c07c5700ed7c07b5b00ed5c07b53046d2c06a5f01296c06a5701294c06a4700e8ec03a370128cc0795f01e55c0a94f02a51c0a93f00e4dc0492f01a49c0785f01e15c0c84f03211c0c83f00e0dc0482f01a09c0a81700f1bc07c6b00f19c07c6301ad9c07b6601ad9406b55b30d5006b4fa0cd3806b4d01a9bc06a6e0129ac06a6701298c07a6200e92c03a4701290c06a3701a8d806a3501e5bc0796702a53c0394701a4fc0693d01a4dc089350124bc0692701e1bc0786703213c0384701a0fc0583d01a0dc058350120bc0682702a05c06d6f01b5b806d6d00edbc03b6d012dac04b6900ed9c03b6501ed8c04b6100ed7c07b5b01ed6403b5701ed4c0bb5101a9bc07a6e00e9b403a6c0129ac04a6900e99c03a6501298c07a6201298406a5f01e97806a5d01296c06a5701a95404a5301e94803a3b00e8dc04a3301e5bc0896d01e59c0796501e57c0795702a4fc039370124bc0692701e1bc0786e0161b40586c01e19c0586501e1880785f01e15c0b83f00e0dc0482f01a09c0a81702edf004b4400f1bec946b00f19ea546301adbc0bb6e01adb406b4fa40d3806b4d01a9bc04a6b01a99c04a6300e92c03a4701290c06a3701a8d806a3503a5bc0e96703a53c0394701a4fc0693d01a4dc089350124bc069270321bc0c86703213c0384701a0fc0583d01a0dc058350120bc0682703205c07b7400ed900ba640128e006a3000f19007b7400ed9003a6c00e99006a3c0128d004d6f0135b804d6d00edbec736b00ed9ec636300ed7c03b5d01ad6c06b5a00ed5c06b5600ed5406b5301a9bc06a6d01a9ac06a6a01a99c07a6601a99406a6300e97c03a5d01a96c06a5a01a95c06a5600e95403a5401a94c04a3f0128f804a3d03a5bc0e96701a57c0695703a4fc0393701a4bc069270321bc0c86701a17c068570320fc0383701a0bc0682703205c03c6f02f1ac03c6702f18c0bb6f01adac07b6a02ed9c07b6601ad8c04b4f012d3804b4d0129bc06a6e0129b404a4f00e92c03a4a00e91c03a4601290c04a3702e8d804a359905be2616702e53c0394701a4fc0b9370124bc049273901bcb806702e13c0384701a0fc0b8370120bc0482704e05c03c6f02f1ac03c6702f18c08b6f022db808b6b01eda808b6701ed9808b6303ad8804b4f012d3806a6f0129ac06a6701298c03a4b00e91c04a4300e8dc03a350225380693e01a4980986f02619c0984f00e11c0883f0160f4088370160d40482f01a09c03c6fb491ac03c67b3918c0bb6fb34db806b6bb2cda80bb67b28d9806b63b20d8804b4f012d3804b4d01a9bec526e0129ac06a6701298ec426200e92c03a4a01292403a4700e91804a4301290403a3700e8d803a3598c5be2516769c53c0394701a4fd3413d02e4dec31350124bc0692738c1bcb706724413c0384701a0fc0583d02e0dc058350120bc0682704e05c0fd7c0225900895c03f5f005864 16 65535 6 63 11 2047 22 4194303
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2d5a86aa25897ab970296c19642960187f983527f117567711167e564cc5b66522545343f5735293404308e2ec721761e4c1e401e011e0018570dea0bc8002f 0x1f5b803d6a01359803d6204716407b6a00ed9803b5600ed5411b4a00ed1803a5d01296406a5500e94406a3d00e8d40395d02a5540385d01615404e7e0139f406d7e00f5f68357c01f5b803d6a01359803d6201b1fafe47c01ade803b7901ade003b7600edd403b7400edc407b6a00ed9803b5600ed5406a7e01a9f406a6e0129a407a6201298403a5d01296406a5500e94406a3d00e8d40a97d01a5d40395d02a5540c87d01a1d40385d01615407c6a01f19811c5a04715803b6e012da804b6601ed8803b5e01ad3806b4d01a9b807a6201a97806a4d01a91406a3d00e8e406a350128c40a93d02a4d40583d0160d404e7e0139f406d7ebf15f003c7d01b1e806c7901b1e006c7600f1d406c7401f1a807c6600edf803b7d00edf003b6e012da804b6601ed8806b4e01ad3406a7e01a9f6f027c01a9b804a6901e98804a6101a93406a4501a8f403a3901a8d404a3102a5f40697502a4f40a9350321f4068750160f40583502ad70089440224f00cb5c0161100583c00f1bc07c6b01f1a803c6701f19aa446300edbc03b6e012dac04b6a01ed9c04b66a90d8c03b6201ad3c06b4e01ad3406a6fbc09b804a6b01298ee626201a93c06a4d00e92c03a4701a91404a4301a8fc06a3d00e8ec03a3901a8dc06a350128cc03a3102a5bc079676c853c03947be84fc0893dbe44dc089350124bc069270361bc0786726013c03847be00fc0583dbdc0dc058350120bc0682704e05c07c6a00f19804b6a00ed8803b4e00ed2803b4600ed0807a6e01e98806a3d00e8e403a3500e8c40893d0224d40583d0160d407d6e00f5b411c5901eda803b6900ed9803b6100ed5803b5500e97404a5901a95403a5100e5740a95500e174058550139f804e7d01f5f803d7dbd55f007d6e00f5b407c7ebd11f003b7d00ede403b7500edc407b6a00eda403b6600ed8403b5600ed5407a7e02e9f407a6e0129a407a6201298403a5d01296406a5500e9440a97d01e5d40a96d01e5940395d02a5540587d0161d40385d01615403c6d01f1a807c6600f19403b6e00edb40bb5e01ed3807b4d01a8f404a3901a8d404a3102a4f40a9350160f4058350139f804e7d01f5faf257c00f1f407c7900f1d6a447100f1b407c6a01f19803c6501edf80bb7d02edf003b6e00edb407b4e01ed3407a7eb809f407a6e0129a407a6201298406a3d0128e406a350128c40a97d01e5d40a93d02a4d40587d0161d40583d0160d404d6e0135b407b6a01ed9806b5a01ad5804a6a01299803a5a01295806a3e01a8f404d6f0135b804d6d01317c04c5e01317406b6e01a9bc06a6b01a9a406a6701a98ef026101e97c07a5b01e95c07a5301a93c06a4b01a91c06a4301a5bc0696701e57c0795701a53c0694702a4bc0a92701a1bc0686701e17c0785701a13c068470320bc0c82702a05c04d6f0135b408b6f00edb408b6b02ada408b6700ed9408b63022d840ab5f01ed6c07b5702ad4c06a6f01a9b406a5f01296c04a5301a8fc04a3b01a8dc04a3301a598079560224f8069260221bc0586d02219c0586502617c078570260fc098370120bc068270135bc04d6e0135b70246ebfd1b2fd36f00edb406b6bb2cda406b6700ed96fb363bd8d86f335f01ed6c07b57bc4d4c06a6fbbc9badf26d01a97eef25e01296c04a5901294ee125201294406a3f0128ec06a370128cc0a96fbb85b40696752c5940a95f01e55db113f6284dc0492f01a49c0c86f0161b4068670161940d85f01e15c9703f2040dc0482f01a09c1381701f1b807c62012db803b6601ad3803b4a00ed1804b420129a807a6602e93804a4201e8f804a3d00e8e404a350128c803a3100e8c00893d0224d40583d0160d407d7e00f5f403d7501f5c803c7600f1d40bc5e01f17404b7d012de807b76012dd40bb5e012d4807b4e012d3407b4c012d2404b45012d0804b41012d0007a7e0129f40ba5e00e96803a5601294807a46012916ec2440128f804a3d01e5340a9450124b40a925016134058450120b405825012d32de25c01a8f004a30012da804b6601ad3804b4201a9b804a6d02e93804a4201a8f804a3d0124b40e9250120b405825b7497003a5403a93003a4802291004a4002249003d7d01f5e807d7600f5d403c7e00f1f407c5e01f17404b7d012de807b76012dd40bb5e012d4804b4d012d2804b49012d22ea346012d16e9344012d06e027e0129f40ba5e012976dc25c00e96803a5601295403a5401294aa524e01293406a4c00e92803a4900e92003a4601291403a4401290804a4101290004a3e0128f5af14dba05140492db684940584d0161140482d01609407c6a01f19804b6a012d9806b4e01ad3406a6e0129b404a4d01291404a3d0128d6e524401317c04c5302e97ee425b02e95ee325301e93c07a4b01e91c07a4302a57c0a95701e53c0794702a4bc0a92703617c0d85701e13c078470360bc0b82702a05c04d6f0135b804d6d01f1b807b6f01adac07b6901ad9c07b63b98d8407b5f01ed6c07b5701ed4c04a6f01e9b804a6db889b004a5f01a97804a5d0128fc04a3b0128dc04a3301e5bc0696701e57c0795702a4fc0a9370124bc0492701e1bc0686701e17c078570360fc0b8370120bc0482702a05e9146800f19003b6c012da003b64012d8004a3801a8d00bb6f01edac07b67b80d8c06b5f00ed7406b5ba40d6406b5700ed5406b5301ad4404a6b0129a804a6901299c06a6601295c06a5601295404a3f01a8f804a3b0128dc04a330128c80a96f01e59c0695f01a574069570225540e93f02e4dc0492f01249c0c86f01e19c0685f016174068570161540c83f02e0dc0482f01209c0c817 16 65535 6 63 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9c3b981b902b8c1ab37aa049e6f9d059b4791e684f484427ae6798579417940758f6aeb62e0572f57005700540c45f93ca537d3309d2375143d0e1808960022 0x3ad7008944c7c0d00893c032d70058440160f003c6fc911baac46b00f19f23463c8118a9236f012dbaac36b00eda803b6700ed9804b63012d8806b4f01ad3806b4d0129ac06a6701298c06a4f01a93403a4b00e91c06a4501290c06a3f01a8f403a3b00e8e406a3701a8d404a3300e8c66c16f8c059db814f00e51f1e13f0224f71d1370224d40492f01a49cec06f30019c9d04f00e11f1c03f0160f71b0370160d40482f01a09c13817a455f003b5c00ed4006a3401f9f403e7900f9d404e7100f5f806d7da415f004d6e0135b403b7e00edf403b6ec64d8803b5e00ed7403b5c00ed6406b5200ed4406b5000e9f806a7d01a9f003a7900e9d403a720129c404a7002e9a804a6901a99804a6101a95806a5500e8f806a3d01a8f003a3500e8c80e97d00e5d40695d03a5540587d00e1d40685d0321540ed6c00f5a008d6400f5800895403adb004b68022d900bb600128e006a340224f004d6f0135bb1736f02adac0ab67c58d8c08b5f00ed7408b5b022d6408b5700ed5408b5303ad4404a6b01a99c04a6301a95c06a5501a8fc04a3b01a8dc04a330225b80695e0224f8069260261bc0986702217c0585d02215c058550260fc098370120bc0682702205404d6f0135b804d6dcd4dbf3436bcbcd9f2936301ad7c03b5dc98d6f1a359c60d5c03b5501ad4ec83510129af0d26a0129a406a67bbc99804a6301298406a57bbc95b0b25501a8fec523e0128ec06a370128ce9c2329ac5be2f16701a57d5415d03a55f151556d44fd8d1370124bc069273ac1bcbf06701a17c0585d03215c0585526c0fc840370120bc0682704e05c03c7c01ed7003d7d01f5e807d7600f5d403c7e00f1f407c5e01f17407b7e012df404b75012dc804b4d012d2404b45012d0407a760129d40ba5e00e96803a5601294b13246012916f52440128f804a3d02a5340a9450124b40a925016134058450120b40482a01209805825c1409006c6cc3c9930a24cc248f004a3001295004d6a01359804d6501317804c5dc249a71026101a9370f24902e91406a4101a5340a94501a1340c8450135bc04d6e0135b407b6f01edac07b6701ed8c06b5fc44d6c0bb5701ad4c04a6701a99804a6501295f0e256012956e22540128ff0823e0128ec04a370128cc04a3201e5bc0796701a57c0a95702a4fc0a9370124bc0492701e1bc0786701a17c0c8570360fc0b8370120bc0482a01209c0482602a05c07b5f01ed6c07b5701ed4c0bb4f046d2c0bb47046d0c04a5f01294c04a4f0128fc04a3b0128dc04a3301e57c0795702a53c0a94702a4fc0a9370124bc0492701e17c0785703213c0c8470320fc0b8370120bc0482702a05c06c6ec311b006b6f00edb406b6b01ada406b6700ed9406b63a0cd8407b5f01ed6c07b5701ed4c04a6f01a9b804a6d01297c06a5e01294c04a5201294404a3f0128ec04a370128cc0696f0225b40696701a5940795f01e55c0a93f02a4dc0492f01249c0686f0161b4068670161940785f01e15c0c83f02e0dc0482f01209c0a8170135b804d6d01eda807b66c28d680bb5601a9a806a66c249680ba560128f804a3d00f1bc07c6b01f1a803c6701f1980bc6300edbc03b6e01edac06b6a01ed9c07b6602ed8c03b62012d3c04b4e012d3404a6fc209b804a6701298c04a6201293c03a4b01292403a4701290c04a410128fc03a3d0128ec04a3900e8dc03a350128cc04a3102a5bc0796702e53c0394702e4fc0893d02e4dc089350124bc049270361bc0786702e13c0384702e0fc0583d02e0dc058350120bc0482705805c0ac6f01f1ac07c6702b18c04b6f012d9c04b63012d3c04b4b012d1c04b4301e99c06a6602293c08a4e02292c03a4a02291c03a4602290c0aa420128fc04a3e01e5980894e0124f80492e0261bc0786702613c098470120fc048370220bc0582d02209c0582500f1b407c6a01f19803c6500edb803b6d01ed3807b4d0128f404a390128d404a31016524059410164f4059390164d40983d0260d40bb5f01ed6c07b57c14d4c04a5f01295c04a530128fc04a3b0128dc04a3301657c0595b01655c0593f0164ec059370164cc0492f01249c0492302617c078570260fc098370120bc0482701607c0581702f1bc07c6b01f19f12463012dbf0d36e012db404b67012d9404b63012d8804b4f012d2c04b47012d0c04a67c2c99804a6501293f0724e01292c03a4a01291c03a4601290c04a420128fc04a3e0128f40a96f01e59db414f02e51c0493f0124dc0492f0124b404927c184940d86f01e19c9a04f02e11c0483f0120dc0482f0120b40482a01209c048260160970402405405c04d6f0135b804d6d01316c06b6fbf8db406b6b01ada406b6701ad9406b63bf0d8407b5f01ed6c07b5701ed4c11b4f046d2c11b47046d0c06a6f01a9b806a6d01a97c06a5e01296c04a5901294c07a5201294406a4f01a93806a3f0128ec06a370128cc0696f02a5b40696701a5940795f01e55c0a94f02a51c0a93f02a4dc0492f01a49c0686f0321b40686701a1940785f01e15c0c84f03211c0c83f0320dc0482f01a09c0a8170471b803c6a01319803c6204717803c5d01eda803b66046d6803b5900ed5803b5100ed1803b4500e93404a4901a91403a4105a5741195500e5341694500e1340584501f1a807c6600f17411c5a04715803c55046db804b6a012d9811b6200ed7803b5d046d3811b4d01a8f404a3901a8d404a3105a4f4169350160f40583501316ef435f01ed6c07b57bc8d4f0134f046d2c11b47c00d0c06a5f01296c04a5301a93c06a3f0128ec06a370128cc0a95f01e55c1694f04651db313f6304dc0492f01a49c0d85f01e15c1884f04611c9903f20c0dc0482f01a09c13817 16 65535 6 63 11 2047 22 4194303
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xe58bc6178c07180e301c11748edcb2b68b35e2194c2047aa6e24d9e9a7334c0894112802482468a57d8a6213c4105e1f042e4038906820d000068000 0xcfcd3004b400169100583401609004b4c01a8f004a3001613005824cf09933b25c0329333a12401609003d7d0375e80dd7600f5d403c7e01717803b7e00edf40db5e036d774224d01292405a450129074023dcf88e73d235ce48c40994d0165140993d0264d40587e0161780584e0160f80583c0160980581600f1bc03c6de651af9746a00f19f9b46600f19403b6f00edb803b6de64d3f9834ee5cd372926fc489aef1267b9c98ece24f00e92c03a47a8890f9023fb208f78623b0128e780237df88d7652330128c66f16f92459dbf14f00e51f5b13f6e44f751137d404d58312f56849cee06f32c19ca004f00e11f4303f0160f7380370160d47a02f17009c1701701b5b00fd6802359006d6002259004e7e0139f6e057e00f5f406d6e00f5b406d6c00f5a803d6900f5a004d6600f59404d6400f58803d6100f58007b7a00ede403b7600edc403b6dca0da803b69c90da003b6600ed9403b6400ed8403b5600ed5407a7a0129e407a760129c407a6601e99403a5d00e96804a5901296003a5601a95406a5400e94403a3e00e8ca6d17d8d05d55916dc5c5940395dcd85540586d0161940385d01615404e7e0139f407c7e00f1f403c7501f1c803c6dab11a403c65b2518403b7600edd40bb6601ed940bb64b80d3807b4d01e9e804a7901e9d804a7101e99807a65b1c93aa124201e8f806a3d01a8f004a3901a8d407a320128c404a3002a5b40a96501e4f40a9350161b4058650160f405835012dc007a6401a8f003a300135b804d6d04716403b5d00ed6403b5500ed4407a6a0129a407a6601298407a5601e95403a3e00e8c80a95d02a5540585d01615408c6e02b19808c6201317804c5d00e93403a4900e91403a4101e5680495901e5580495101e5180794500e4b803922016134058450171b805c6601718804c5e01317403a4d00e92403a4500e9040795a012564079560125440794601e5140392e00e4880984d02611403e7e01f9f403d7eccd5f6ec57c0135b804d6d00f1fb3247c00edf803b7d00edb803b6901ed8803b6100ed7403b5900ed5403b5100e9f806a7d01a9f003a7900e9d403a720129c404a7001e9a804a6901e99804a6101e95807a5500e8f803a3200e5f80a97dcc45f00397500e5c80a96d01e5940a95d02a5540387e0161f73007c00e1d40387201617405855c891a004b68012d8006a34c851a004a6801a98004a3ccb09500492400edb32b368022d9006b600225b004e7e0139f403c7d01f1e807c7600f1d403c6dc9d1ab23469c811a31946600f19403c64a9518403b7e00edf403b6e00edb403b6c012da804b69012da004b6600ed9403b6401ad8aa536101ad8007b4e01ed3407a7a0129e407a760129c407a6601e996c624ea8090806a3dcb88e804a390128e32d23601a8d406a340128c55816dc58595b613dca84d40586d0161940583d0160d406d6c00f58003b6401a95003c6400edb006b6001a8d004e7e0139f72847ec9d1c806c6e00f1b406c6c00f19406c6201b18406c60012df807b7a00edd804b7200ed9803b6500ed9006b4e01ad371127a0129e406a760129c406a6601a99406a4e01a93406a4c01a9169f24201a8f806a3d01a8f003a3901a8d69f2320128c404a3001a5b40e96503a4f40e93501a1b40c8650160f40583501a9b29156e00f5b403b6a00ed9803b56c94d5403a5d01a95403d7c00f5d003c7c00f1d003b4c00ed2004b400128e006a3401a8d29346d00f1a803c6600f19403b6e00edb403b4d01ad2806a3dc888eb2123601a8d406a34 15 32767 6 63 11 2047 22 4194303
def cc_34_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc002f04b8126dd980e5c1950a54090162c58b02146830999d4098f04390ce40360cd023400c822b1cac02b009c4231019d030c0810008000 0xd789516223c02249009824012d3006a3cd748c00893400f5f40ad7a02b5d803d7500f1f803c7d02b1780ac5d03edf80fb7d03edf00ab5e02ad740ab5cd9093763249d849175f2415b08f404a39d708d404a31d4851808944d484d80984d0261140583d0160d404b4cd5c92006a440124935934c0224f35734c012d0006a445744d008924012d3006a3c0128c00894c5704929527cd50992dd25c03a930089240260900fa7c02a97003d7d02b5e80ad7600f5d403c7e01f17803b7e00edf40ab5e02ad775a24d012925682450129075823dd588e755235d4c8c67017e70057b5214ed484f80893c56c4980584d0161140983d0260d41801500f1bc0ac6b00f19c03b6f00edb808b4f01ed3b2a26f02a9ac0aa67ba098ecf24f00e92c03a47a8c90c08a3f01a8f408a3b0128e408a3701a8d408a330128c40896e0225380893e0224980986f02619c0984f00e11c0883f0160f4088370160d40982f02609c08815012d3004a4801a91005834016d3004b400329134d34c0168f004a300128e3472340128e346234012d2345344d2c9934a25c01693349124016093472541808f34612401609004b4c01a8f3452300160d003d7d0375e80dd7600f5d403c7e00f1f40dc5e0371740fb7e016df40fb7c036d7805b5d036d734f24dd389274c245d2090405a3d0128e7442350128c40994d0265140593d0264d40584601611005836012d333f24801a91004824d04d300583c 14 16383 6 63 11 2047 22 4194303
def cc_34_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6eec06b0029c9a3128c0a3023958d062c28b022427551d407015bc16d09b406b095d4560550254014823e5052a10103430d002830808008 0x3c6fdfd1ac03c6700edbc03b6e012dac04b6a01ad9c04b6601ad8c03b6201ad3c06b4e00ed2c03b4a00ed1c03b4601ad0e8334201a9bc06a6e0129ac06a6701298ee926201a93c06a4e00e92c03a4701290ea624201a8fc06a3e01a8f40e96f03a59c0e94f00e51c0693f0224f40693701a4d40492f03a4b40692701a4940c86f03219c0c84f00e11c0683f0160f4068370160d40482f0320b40682701a0940c817de8d129727cdd899291254dbc4936a024de8d7004b4ca589f375264b789737c24c01a8f36e124da40937425401a9136d124da00937a46a02f19a8f26e0129b404a55dcc9500ba4e0129377923e0128f77823c0124b40492a01249b71125db04900482d0120a80482601609767024dd08d37424c0128f37435a02ed5803c6ddd91a80bc6600f19403b6e00edb417b5a02ed3b7634d0128f404a3a0128e404a38dd48d804a35dcc8d36013dd504d74b03dcf00d404b48dc4d1006a4c02253008944db48d36d24c0128f36d35a02ed5803c6ddbd1a80bc6600f19403b6e00edb40bb4edbcd3404a3d0128e804a390128e36e2360128d76c2340224f4089353e44c74903dce80d768234da093004a3cda0d680bb5600f1b76a46a02f19803c6500edb803b6d02ed3b6a34d0128f404a3a0128e404a38da48d804a35d9c8d00593d0164d4059310260f40983500f5f77d57a02f5d803d7500f1f803c7d02f17b7d45d012d3404b4a012d2404b48decd1804b45ddcd129827e0129f69427c0129977226402e97804a5db70972a524e01293406a4c0128f804a3dd7c537531450124b40492a01249b70125dac4934804dce41140482d0120a80482601609766024012d3004a4801a91008934594d3004b4003a9136234c01a8f004a300128e35e234012d235d3446849f3602646b497006a4c02249009824 14 16383 6 63 11 2047 22 4194303
def cc_34_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8817102b4bcb2e928f0191a96ac635880b0055a1aac25388a31103120403e0a7b04f601e813d006f2cda11a441ed83d007610e811b0834081160008 0x3c5f00f14f9e25f02e96f9d25702e94c07a4f01e92c07a4701e90c0a95f02a55c0794f01e51c0a92f02a49c0d85f03615c0784f01e11c0b82f03609c0a81700f5bc03d6e01f5b403c6e00edbc03b6ee7cdb79c36c00ed7c03b5e00ed7403a6f00e9b803a6b00e99c03a6300e98807a5f01e96c07a5701e94f9423f02e8ef8423702e8cc0396f00e5b80396700e5880795f01e55c0a93f02a4dc0a92f02a49c0386f00e1b80386700e1880785f01e15c0d83f0360dc0b82f03609c0a817a4514003b4c00ed2003b44012d000ba3801a8d003d7e00f5f403d7c00f5d803d7500f5d003c7600f1d403c7400edf803b7d00edf2d125d00e96403a55aa494407a4d0129279a245012906c923d02e8e77f23502e8c40a95d00e5540794d02a5140a93d02a4d40d85d00e1540584d0161140d83d0360d403c6f00f1b803c6d00f19c03c6500ed9c03b6600ed9407a6f01e9ac07a6701e98c03a4f00e92c03a4700e90c07a3f01a8f407a3b0128e407a3701a8d407a330128c40796f01e59c0394f00e51c0793f01e4f4079370224d40a92f02a49c0786f01e19c0384f00e11c0783f0160f4078370160d40b82f03609c0a81700f19c03c6600f19403b6f00edb803b6d01e9bc07a6b01e99c07a6301e93c07a4b01e91c07a43e4c8ff8f23be0c8df7d23301e5bc0796701e53c0794702a4fc0a93702a4bc0a92701e1bc0786701e13c078470360fc0d8370360bc0d82702a05c03b6ce591f39537c02edb00bb7c012d500bb7ce3492006a44c848d004b4ce2892006a4402253003d7de4d5eb9457600f5d403c7e00f1f6c945ee4d1740bb7e02edf40bb7cc8cd7b9235dc80d7004b4e012d3404b4ce3892804a49e249238224601a91406a4401290782236e208d76414dd605156c13de444d74f04dd001140583d0160d40bb7cc88d7004b4c01a9137c234e308d38c24c02edb80bb6d02ed3b8d34de2c8d804a35de08d16513de284d40583d0160d406a3c0128c003a5802a94006a4402251003d7de3d5e80bd7600f5d403c7e00f1f40bc5ee3d1772e37e012dc80bb5e012d4b8e34e012d378934c012d1404b42012d0404b4000e9f804a7a01e9d803a7202e97803a5a00e95804a52e2091804a4501a91004a3e0128f76314dd585140493d5904d40492de1c4974e04dcf81140483d1880d40482d0160978537c02e8c37a230012d300ba7cc8497004a3c012d300893400f5f78357ae115d803d7500f1f804c7a01f1d803c7201f17803c5a00f15aa445200edf803b7ddfcd7b8335d012d3804b4d012d332d27eba89cad025eaa094b8224ea949378223e01a8f406a3c0128e77b2320128c777230e0453568145d844f7551356184b56012501613405845d300f73d0351f40b45d02501ed4003b4c00ed2003b44012d02a725001292006a44 15 32767 6 63 11 2047 22 4194303
def cc_34_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3b7aa269db293e79342930192829241872d7d28732865775c644ff2476237bf31982b9821691a1d12dd037e000d 0x6d6f01b5b804d6b0135a806d6701359806d6302f58803b6b00ed9c03b6300ed7c03b5d00ed6c03b5900ed5c03b5500ed4c03b5101a9bc06a6e0129ac06a6701298c0ba6200e97c03a5e00e97403a3f00e8ec03a3a00e8dc03a3600e8cc0e96f03a59c0695f0225740695701a5540393f00e4dc0492f01a49c0c86f03219c0685f016174068570161540383f00e0dc0482f01a09c0c8170235bc08d6e00edac03b6700ed8c03b5700ed573626f02a9ac0aa6702e98c08a5f01a97408a5b01296408a5701a95408a5301294403a3f00e8ec03a3700e8cc0896e00e578039360224b80986f02619c0885f016174088570161540383f00e0dc0982f02609c0881500f5bfad56e00f5b403b6bec8da803b6900ed9c03b6600ed8c03b6100ed5c03b5600ed573526f02e9aef326702e98c03a5f00e97403a5b01296403a57ed495403a5300e94403a3f00e8ec03a3700e8ce7116f92859c0395f00e57403957ed05540393f00e4dc0b92f5d449cef06f33019c0385f00e174038570161540383f00e0dc0b82f1c009c0f81700f5bc07d6e00f5b403b6700ed9803b6500ed5c03b5601ed579c35401e9bc07a6b01e99c07a6300e97c03a5b00e95c03a5301e8fc07a3b01e8dc07a3301e5bc0796700e57c0395701e4fc0793702a4bc0a92701e1bc0786700e17c0385701e0fc0783702e0bc0d82702a05c0fb7c0225100893c03edf0058440160f003c6f00f1b403c6700f19803c6500edbc03b6e00edb6e026f01e9ac07a6702e98c03a4f00e92c03a4700e90ea523f01a8f40ba3b0128e78823701a8d40ba330128c40a96f01e59c0394f00e51fb113f0224f7b01370224d40b92f5d049c0d86f01e19c0384f00e11faf03f0160f7ae0370160d40b82f1b809c0f81701f5f803d7d00f5d407d7200f1d803c7502f17807c5d012de807b7602ed7804b5201ed3804b4d01ed3004b45012d0804b41012d0007a7e00e9e803a760129c80ba5e00e96803a5601294807a4601291406a440128f804a3d01e5340a9450124b40a92501e1340d8450120b40582501f5f803d7d00f5d407d7201f1f803c7a00f1d804c72b2517803c5a00f15aac45200edd803b75e68d7807b5d012d3804b4d012d3007a7a01e9dad425eab894807a4e01e93407a3e01a8f406a3c0128e407a320128c407a3002a5340a94501e4f40a9350161340584501e0f40d83500f1bc03c67e6918c06b6f012db806b6b00eda803b6700ed9804b63012d8806b4f01ad3803b4b00ed2803b4700ed1806b43a40d0806a6f0129ac07a6a01a99c06a6601298c06a4f01a93803a4b00e91c04a43ab490806a3f01a8f806a3d02a5bc0796703a53c0394701a4fc0893d01a4dc069350124bc069270321bc0786703213c0384701a0fc0583d01a0dc058350120bc0682703205c03c6f00f19c0ac6300ed9c03b66022d3c08b4e02a9bc07a6b01e99c0aa63b4c93c03a4b00e91eab2430228fc06a3d0228ec04a390228dc06a350228cc04a3101e5980894e01e4f80986f01e19c0984f00e11c0883f0160f4088370160d40982f02609c03c6fec91b803c6d00f19c03c65e6518f9746200ed9c03b6600ed979934feb4d3b9734dcd09bc07a6b01e99eeb263b4893c03a4b00e91eaa24301e8fecb23deb08ec04a39eac8dfaa23501e8cc04a3102a5bc0796770453c0394701e4fdbc13d02a4dfa913561c4bd711270361bc0786728413c0384701e0fc0583d0360dc058351f80bc6c02706405c07c5b00ed7c03b5b00ed4c03b4fcc897c07a5b01e95c0ba5305e93c0ba4b04691c0ba4300e8fc03a3b00e8dc03a3302a57c0795705a53c1194700e4fc0393702e4bd7012703617c0785706213c1184700e0fc0383702e0bc6b02703e05c06d6f01b5b404d6b0135a406d6701f59406d6301358403b6f00edb403b6b00eda403b6700ed9403b6300ed8403b5f00ed6c03b5300e99c03a6600e99406a5f01a97804a5b01e96806a5701a95804a5302e94803a3f00e8f803a3b00e8e803a3700e8d803a3300e8c80696f01a5b4069670225940a95f01e55c0393f00e4dc0492f02e4b40692701a4940686f0161b4068670161940c85f01e15c0383f00e0dc0482f02e0b40682701a0940c81701b17c0bc5b01f15c06c5300e97c03a5b00e95c03a5300e93c03a4b00e90c0695f02e55c0a94f01e51c0392f00e49c0685f02e15c0d84f01e11c0382f00e09c0f81700ed7c03b5b00ed4c04a5f01296c04a5701294c03a3f00e8ec03a3700e8cc0a95f01e55c0393f00e4dc0492f01249c0d85f01e15c0383f00e0dc0482f01209c0f81701f5bc07d6d00edbc03b6d00ed7c03b5b00ed4c08a6f01a9b408a6b0129a408a6701a99408a630129840aa5f01e96c07a5702a94c03a3f00e8ec03a3700e8cc039660225780795600e4f8039360224b8089260221bc0586d02219c0586502617c0785700e0fc038370260bc0982702205407c5f01f15c08c5300e97c03a5700e94c03a4f00e92c03a4302257c0a95b02a55c08953cc453c0794b01e51c0b94300e4bc0392b00e49c0392302217c0a85703613c0784700e0bc0382702e07c6901701717c05c5701714c03a5f00e95c03a5300e93c03a4b00e90c0595f01656c0595701654f3014f01e52c0794702e50c0392f00e4ac0392700e48c0585f01615c0984f01e11c0382f00e09c0981f02605c03d6f00f5bb9856d00f1bba746c00edbc03b6e00edb403b5f00ed7803b5b00ed6403b53e6cd4803b5100e9bc03a6ee989b7a526c00e9ac03a6900e99c03a6500e98c03a62012987a4260cbc97c07a5b01e95c0ba5300e8fc03a3b00e8dc03a3300e5bc0396ee8c5b7a216c00e59c0396500e5880a95f01e55c0393f00e4dc0b92f5b449c0386f00e1b80586de841b00386700e1940386203617c0785700e0fc0383702e0bc6802703e05c03d6e00f5b403d6200ed7803b5de588f40ba39e148d40ba3102a4f40a9350360f40d835 16 65535 6 63 11 2047 22 4194303
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_29 (Nat.sub p 928)) (cc_34_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_34_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_34_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_34_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x3b44abda155005aff531bbae27fd7137eb81ff5c0dfa969dd4a3bea51bf528d7a926a00b5be86367429b7a14d9d0a60e84b6f425b3a10d800b57e71b6f3a97f9d4afce36cce2337349173869f9c34ece1a6f2b1f3956f9c8d76e462ef22d779126b9c23fe1e2ef0ed3b8a69bc624ce291b7144d787699c3a46e1c92e708ef856f9c0d76e05aef028fb8129b9c237dfe35e708d7668bbbe24cd99a36f11ab7847dbc23cd99a26e6d377346dba35adcd1a6cc99371689b3125db1a6ed88db6d6b5b6234d98926ced376746db435ad9d1a6cc09338467ae24dd7124ec4d335c48bb0264d7120ebc9535d461ae235ce09fea493759699a923dd5da66a48e75246baa264d4918ea44fb3826f9c135d1126e889274d699a2245d253269297349249a2241d192a68c49345461a2235ce01fe72937416999ca3dcfda66728e73946b9d264ce92e674493394639c037005a9e6c557156df8ab6bcc2bee611f3302f99807cc55b3e548eb2a46d96254cadb46544d7156c793c7ec9e3962ad6f256ab8dc6ec6e31e428eb2146d8dc62c7c1a6364ff1b26f8d83fc6c1be2ad67196c58ab57c59b7e2cd8f152aa00a5fc4d2360918f0e6b787a61c3d24e1c95b046dd8646cc1133612d6b094b58426ec1127608497056a7820240052dddd1bb0069f80343bba365fd1f2ee6df7e57cbb9b1dee4fef726f7b83fbdc1bddcd86f4af97a47cbb9afde55f2ee6a778261bb92f5dc5b4014af76244b5a35dd0d1ae868974145b5a31dc4d86e548971a5bb8d29dc49b2d66cd70363b59375ba8dadd26b6e462b59275af18ed84ab6c254b5d215ac494014a769a36b4c9ad871aecf6bb67a36b3c9ad8718ec36dd66354b0db5586d9ac98d761b62b19b5d8cd8ec34dd61a62b0c9a8028febe2bf5f157af82fd7c15ebb4dd5da66aec928028eeb08d55a13fadc265684deb407f5a037ac231560536b02995804c0051bd56d1aab68955a46aaca2ce71aea38bb51b46a9e35546d12a349d51a46a8ca2ce718e9d6d74eb63a75add3c9269d4ad39b6ea19b5d344d6866d343363a55a6d2a8da9526b43361a4e3850cd6e918c543359a3d1a50cd4e8daf94315fa2c3650c55e892494457ca182fd0c15e734dd4146ca09b0d04d46734cd39a4e9fd244f71ae7b8c73e0269ed314e6496746b73ab4d9d51b4ecd6a754693a3539cc120028ce586df38136961b1cb0d666c6fb3635996137cd493a584c7343619612acc91a6646fd322729611fcc49fa58477304729611bcb31a6596fd2ca7e969b4cb455a594f92c233004afb86dbdc36c726a3f94da649a8ee4d46f2823c939a249c9924d466e1b6192ebe386d7dc36a721b7d90db8c891f2448e12237c90dacb869be41ac91eb6f8f5b1c7c0da3d6b2e1a6d8e638c751c23949ce1a638dd274615f2306e31836d8c638464952316e11835970d2fc591c62d8e11624e70d29c4d1c6266fd1336e8993944c989c347f0fc7288d2343f1c21f4fd0fa7c87d373868ee198e50d93e86c1f4331c2198c4e1a377fe3f3ff1c9ff8e30a3467fe38422df2116e0ffb7e7fdbe41b5f20d6e0ffb6e7fd3f41217a090a4ffa7c81d2a40d5f1ff4dd0056e80d2a4015b6006c30015e7fd363868cdf44c2fa12f7e9b83f45f1f4256fc3707d093beadc1f52d8fa12370caf3be9b5df4c2f824977cb6bdc4f9df2c2f5a7c7acb83be4bde86e0f417c77c95bccdc1df24ef037c781b83c09f1e02f8f015c77c91b861b9ce49ee724376d24b9c53dd927ce71437592f3ac549ce25eea15e73895ba4d49ce24ee7a5e73caf39c48dc30d8e236172d27388985c58e0e2a7c7153638cd81c5048e223370c3100255d958d6e013665631b2adb9bd69ccab6a6ee3632ad99956c4db4696d9bf36cdc9954decaa6b6cabe3651c5954ced647e6b23935b1b9ad8c4d625c65531b515e9a88f4d447265527b4d171a08f4d0472681bf342de1a16e0d027e65521b3d1899546acb363658b7b34531962c6cb13f65cbe32c4cd952dc0093f626353228fd9146ec4c6263a3931d1a1894dec5d7c62e3831299d8949a009375e635b08d198449cc22465e631b00d8d818c4c03595e5372fb1b17d6c2bca665e5272f45b97929c0092f5d9b4aecda0f18deb945e5c9a4ae4d20f18d6b757c5b9b8adcdc0f18ceadb4e56da52b6d255b690adb4659d322b6d0965698ada4a5892a2c48f161460ada4657caa2b88c15c270ae13456ca31e318d556deaab6355a372ad189556b278b6e5492f2a4930f16d6a824e3c5b52991b14c6c2a63603c5b3294978f16c69dc6f4ee31a7693d448dca24624ed27284d713b4969da474fd26278d513d4889e2644ed219e2d89358d69ac634d9b4a6cd85356dc78b4e4aeb92649712b8f49825c4ae3925ade12d6e095a7e4ad261e2d2d20afc905724823d2411c9246f0923704813f24299121498902723c5a1a3c954f28dc8e45c3ca359e518d176948bb4645ca31e5189158e07926f449b4a24d84f24dc86b7c4352e21c9510d4787926b42abe215180f24ce8426c415ba20a991054b8792633cd371e69b4f34aa79a543cd271fc950f349a7e2543cd1e9f4550f324c7c2543cc151e8550f42787a0143cc131e4988f168400927369b79b4d8cda6b276359369379d4938da4c6743613692a9c91a4e46fc722723691f9c49f8da4766fc7237ca61b48dcdb8d26db7e36d3f1b48cc010be6c35c33d1f9acd30cf4766a14c33d1b9a48f0d06886825c33d19946d84cdaf851b5f28da9995590c76de63b6331dac9469b4c549c6057c301b89831c0c16e06035928d2f9791c4bd8e05e24e28d299711c4b86dc5c26228d1f96c918b38e059a7c2cd371468ecaf8e057c622bca61468dca48e25634629238148df0a8af854370291b71489f0a5af85226e28d1980215c8c8d646463231b7118d989c8d24e37e231379189ac98af84c471231339291f8958dc4a25c231319255e88c49e47b7e23d3f11890c8d8c4462350041f9011a88847e442372023110b1c8858d04026f20abe1051c0804ce4024d0041b8e71ac7b68c3da4e1ed230e718c776c63c4621ddac8e69b8756c239a661cd270020bc716d00dc6f1bda40db1786d6900dc6b1a6be0d2dc0692f80dc67175a50bad20644c832124175a10ba9285f4a82fa3c17c920bc8c05d48c0dc6316d27036da8488de24463121278ab1b8558c42424e149ae0a49f0484962815c1212389c930496a824a7c12d22092990492482424306db108c9541c8dc2245c0723583918c40694203460723107d1c01c4de1db690edb08389b8366f81b25c0dd2a06c8f01c4d61957c0ca300645f01c4ce1826c0adba0569902b4b8162640ac9203898c1d4dc0ea6d0752a83a9501d49c12254075268449501d47a0f16c078aa03c4f01d24c0e26206da100209c028d60c14600a3182cd78026d60a35e009b1824df8026860126a0093101c5b8024840616e0091d00ed84088e00426c01d19804598034d60225c00d318045380102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 fullMask g_34 ep_34 950 bds_34 (dagTraceF fullMask rootStock 10 f_34) (cur_34 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_29 : treeBlockF 928 950 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nj_34_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_25 (fun _ h1 h2 => treeBlockF_at nb_34_26 h1 h2)
theorem nj_34_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_26 (fun _ h1 h2 => treeBlockF_at nb_34_27 h1 h2)
theorem nj_34_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_27 (fun _ h1 h2 => treeBlockF_at nb_34_28 h1 h2)
theorem nj_34_29 : ∀ i, 0 ≤ i → i < 950 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_28 (fun _ h1 h2 => treeBlockF_at nb_34_29 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 950 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 950 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := nj_34_29
theorem lb_34 : LowerBin fullMask rootStock g_34 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def wg : List Gate := [⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [16, 11]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3936936096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241824 * 2 ^ 32 + 3936936096)) (12 - 1) := by
  rw [show canon fullMask (4008241824 * 2 ^ 32 + 3936936096) = g_34 by decide]
  exact lb_34

end PEqualNP.Outside.L_meta_88221

theorem PEqualNP.Outside.L_meta_88221 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3936936096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3936936096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88221.table2_from_lowerBin (4008241824 * 2 ^ 32 + 3936936096) 12 PEqualNP.Outside.L_meta_88221.root_lb PEqualNP.Outside.L_meta_88221.wg 17 rfl PEqualNP.Outside.L_meta_88221.wfits PEqualNP.Outside.L_meta_88221.weval
