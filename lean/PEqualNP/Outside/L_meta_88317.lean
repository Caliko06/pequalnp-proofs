import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88317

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

def m_0 : Nat := 0xa0a00000a0a
def s_0 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_0 : Nat := 0x20000020a
def ep_0 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_0 : ep_0 = edgePack 0xa0a00000a0a g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x22222222
def s_1 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_1 : Nat := 0x20222
def ep_1 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x22222222 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xa0a0a0a
def s_2 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_2 : Nat := 0x2020a
def ep_2 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_2 : ep_2 = edgePack 0xa0a0a0a g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xc0c0c0c
def s_3 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_3 : Nat := 0x4040c
def ep_3 : Nat := 0x4080000000000040008000000000000000000000000000000000000000000040400
theorem epk_3 : ep_3 = edgePack 0xc0c0c0c g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xaa00aa
def s_4 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_4 : Nat := 0x2002a
def ep_4 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_4 : ep_4 = edgePack 0xaa00aa g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf000f00
def s_5 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_5 : Nat := 0x1000700
def ep_5 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_5 : ep_5 = edgePack 0xf000f00 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xaaaa
def s_6 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_6 : Nat := 0x22a
def ep_6 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_6 : ep_6 = edgePack 0xaaaa g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf0f0000
def s_7 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_7 : Nat := 0x1070000
def ep_7 : Nat := 0x60000000000000000000000000000010200000000000001040000
theorem epk_7 : ep_7 = edgePack 0xf0f0000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f000000000000
def s_8 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_8 : Nat := 0x107000000000000
def ep_8 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_8 : ep_8 = edgePack 0xf0f000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_10 : Nat := 0xff0000
def s_10 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_10 : Nat := 0x170000
def ep_10 : Nat := 0x6000000000000001200000000000000140000
theorem epk_10 : ep_10 = edgePack 0xff0000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0xff000000000000
def s_11 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_11 : Nat := 0x17000000000000
def ep_11 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_11 : ep_11 = edgePack 0xff000000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_11 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 1 bds_11 (dagTraceF m_11 s_11 3 f_11) (cur_11 0) s_11 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 1 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x2222222222222222
def s_12 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_12 : Nat := 0x2002200020222
def ep_12 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x2222222222222222 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xa0a0a0a0a0a0a0a
def s_13 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_13 : Nat := 0x200020002020a
def ep_13 : Nat := 0x20800000000000002080002000200020008000000000000000000020002000202000000000000000000
theorem epk_13 : ep_13 = edgePack 0xa0a0a0a0a0a0a0a g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_13 : ∀ b ∈ bds_13, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xc0c0c0c0c0c0c0c
def s_14 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_14 : Nat := 0x404040004040c
def ep_14 : Nat := 0x800000400000004080004000000040008000000000000000000000000000000000004040400040400
theorem epk_14 : ep_14 = edgePack 0xc0c0c0c0c0c0c0c g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_14 : ∀ b ∈ bds_14, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaa00aa00aa00aa
def s_15 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_15 : Nat := 0x200220002002a
def ep_15 : Nat := 0x800000020000000280000000000000000000200000002000800020022000200200000000000000000
theorem epk_15 : ep_15 = edgePack 0xaa00aa00aa00aa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_15 : ∀ b ∈ bds_15, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf000f000f000f00
def s_16 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_16 : Nat := 0x100050001000700
def ep_16 : Nat := 0x20000000400000006000000000000000000000000000000000001000000010002000100050001000400
theorem epk_16 : ep_16 = edgePack 0xf000f000f000f00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_16 : ∀ b ∈ bds_16, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaa0000aaaa
def s_17 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_17 : Nat := 0x220000022a
def ep_17 : Nat := 0x20800000000000000000000002200000028000000000000020800000022000002200000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaa0000aaaa g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_6, s_6, 4, g_6)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_6
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f00000f0f
def s_18 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_18 : Nat := 0x5070000070f
def ep_18 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_18 : ep_18 = edgePack 0xf0f00000f0f g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff000000ff00
def s_19 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_19 : Nat := 0x150000001700
def ep_19 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_19 : ep_19 = edgePack 0xff000000ff00 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_19 : ∀ b ∈ bds_19, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xaaaaaaaa
def s_20 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_20 : Nat := 0x2022a
def ep_20 : Nat := 0x2280000000000020028000000000002020800000000000202200000000000000000
theorem epk_20 : ep_20 = edgePack 0xaaaaaaaa g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_4
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_20_1 (Nat.sub p 32)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 43 bds_20 (dagTraceF m_20 s_20 6 f_20) (cur_20 0) s_20 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 43 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := nj_20_1
theorem lb_20 : LowerBin m_20 s_20 g_20 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x33333333
def s_21 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_21 : Nat := 0x11131333
def ep_21 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_21 : ep_21 = edgePack 0x33333333 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_21 : ∀ b ∈ bds_21, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xcccccccc
def s_22 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_22 : Nat := 0x4040c
def ep_22 : Nat := 0x4080000000000040008000000000004040c00000000000000000000000000040400
theorem epk_22 : ep_22 = edgePack 0xcccccccc g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_22 : ∀ b ∈ bds_22, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f
def s_23 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_23 : Nat := 0x107070f
def ep_23 : Nat := 0x6080000000000060008000000000000000000000000010202000000000001040400
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_5
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_23_1 (Nat.sub p 32)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 43 bds_23 (dagTraceF m_23 s_23 6 f_23) (cur_23 0) s_23 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 43 (dagTraceF m_23 s_23 6 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 43 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 43 (dagTraceF m_23 s_23 6 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 43 (dagTraceF m_23 s_23 6 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 43 (dagTraceF m_23 s_23 6 f_23) cur_23) i = true := nj_23_1
theorem lb_23 : LowerBin m_23 s_23 g_23 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f00000000
def s_24 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_24 : Nat := 0x107050700000000
def ep_24 : Nat := 0x400000000000006000200000000000000000000000001020002000000000104050400000000
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff
def s_25 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_25 : Nat := 0x17003f
def ep_25 : Nat := 0x280000000000000000000000000006000c00000000001200300000000000140000
theorem epk_25 : ep_25 = edgePack 0xff00ff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_10, s_10, 4, g_10)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_10
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00
def s_26 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_26 : Nat := 0x11001700
def ep_26 : Nat := 0x6000000000000000000000000000000060000000000110012000000000011001400
theorem epk_26 : ep_26 = edgePack 0xff00ff00 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_9, s_9, 4, g_9)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_9
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00000000
def s_27 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_27 : Nat := 0x17003700000000
def ep_27 : Nat := 0x20000000000000000000000000000600040000000000120032000000000014000400000000
theorem epk_27 : ep_27 = edgePack 0xff00ff00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff
def s_28 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_28 : Nat := 0x173f
def ep_28 : Nat := 0x28000000000000060c00000000000012300000000000001400
theorem epk_28 : ep_28 = edgePack 0xffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_9
theorem sub_28 : ∀ b ∈ bds_28, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000
def s_29 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_29 : Nat := 0x11170000
def ep_29 : Nat := 0x60000000000000006000000000000111200000000000011140000
theorem epk_29 : ep_29 = edgePack 0xffff0000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_10, s_10, 4, g_10)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_10
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff000000000000
def s_30 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_30 : Nat := 0x1117000000000000
def ep_30 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_30 : ep_30 = edgePack 0xffff000000000000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_11, s_11, 4, g_11)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_11
theorem sub_30 : ∀ b ∈ bds_30, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xaaaaaaaaaaaaaaaa
def s_31 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_31 : Nat := 0x200220002022a
def ep_31 : Nat := 0x20800000020000002280002002200020028000200000002020800020022000202200000000000000000
theorem epk_31 : ep_31 = edgePack 0xaaaaaaaaaaaaaaaa g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 7, g_20), (m_13, s_13, 5, g_13), (m_15, s_15, 5, g_15)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_20
  · exact lb_13
  · exact lb_15
theorem sub_31 : ∀ b ∈ bds_31, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 7 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0x3333333333333333
def s_32 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_32 : Nat := 0x1113113311131333
def ep_32 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000001110110011101000
theorem epk_32 : ep_32 = edgePack 0x3333333333333333 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_21, s_21, 5, g_21), (m_1, s_1, 4, g_1)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_21
  · exact lb_1
theorem sub_32 : ∀ b ∈ bds_32, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xcccccccccccccccc
def s_33 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_33 : Nat := 0x404040004040c
def ep_33 : Nat := 0x800000400000004080004000000040008000404040004040c00000000000000000004040400040400
theorem epk_33 : ep_33 = edgePack 0xcccccccccccccccc g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_14
  · exact lb_22
  · exact lb_3
theorem sub_33 : ∀ b ∈ bds_33, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xf0f0f0f0f0f0f0f
def s_34 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_34 : Nat := 0x10705070107070f
def ep_34 : Nat := 0x20800000400000006080006000200060008000000000000000001020002010202000104050401040400
theorem epk_34 : ep_34 = edgePack 0xf0f0f0f0f0f0f0f g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 7, g_23), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_23
  · exact lb_14
  · exact lb_16
theorem sub_34 : ∀ b ∈ bds_34, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 7 f_34) (cur_34 0) s_34 7 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 7 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff00ff00ff
def s_35 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_35 : Nat := 0x1700370017003f
def ep_35 : Nat := 0x800000020000000280000000000000000000600040006000c00120032001200300014000400140000
theorem epk_35 : ep_35 = edgePack 0xff00ff00ff00ff g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_25, s_25, 5, g_25), (m_10, s_10, 4, g_10), (m_27, s_27, 5, g_27)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_25
  · exact lb_10
  · exact lb_27
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x383838206458514c3840325421243828823f723b42371233383a3822001f 7 127 3 7 11 2047 16 65535
def f_35 : Nat → Nat × Nat := unpackForestF 0xa3f28eec58a530a37495112428cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 9 bds_35 (dagTraceF m_35 s_35 6 f_35) (cur_35 0) s_35 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 9 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff00ff00ff00ff00
def s_36 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_36 : Nat := 0x1100150011001700
def ep_36 : Nat := 0x20000000400000006000000000000000000000004000000060011001000110012001100150011001400
theorem epk_36 : ep_36 = edgePack 0xff00ff00ff00ff00 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_19, s_19, 5, g_19), (m_26, s_26, 5, g_26)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_19
  · exact lb_26
theorem sub_36 : ∀ b ∈ bds_36, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 5 f_36) (cur_36 0) s_36 5 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 5 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffff0000ffff
def s_37 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_37 : Nat := 0x15370000173f
def ep_37 : Nat := 0x20800000000000000000000002200000028000004040000060c00001032000012300000150400001400
theorem epk_37 : ep_37 = edgePack 0xffff0000ffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_28, s_28, 5, g_28)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_18
  · exact lb_19
  · exact lb_28
theorem sub_37 : ∀ b ∈ bds_37, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x1fffdfdfe61f 4 15 3 7 6 63 9 511
def f_37 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 1 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37 : treeBlockF 0 1 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 1 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 1 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := fun _ h1 h2 => treeBlockF_at nb_37 h1 h2
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffffffff
def s_38 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_38 : Nat := 0x1117173f
def ep_38 : Nat := 0x6280000000000060028000000000006060c00000000111212300000000011141400
theorem epk_38 : ep_38 = edgePack 0xffffffff g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 7, g_20), (m_23, s_23, 7, g_23), (m_22, s_22, 5, g_22)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_20
  · exact lb_23
  · exact lb_22
theorem sub_38 : ∀ b ∈ bds_38, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 7 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xffffffff00000000
def s_39 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_39 : Nat := 0x1117153700000000
def ep_39 : Nat := 0x420000000000006002200000000000604040000000011121032000000001114150400000000
theorem epk_39 : ep_39 = edgePack 0xffffffff00000000 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 5, g_24), (m_27, s_27, 5, g_27), (m_30, s_30, 5, g_30), (m_11, s_11, 4, g_11), (m_8, s_8, 4, g_8)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_27
  · exact lb_30
  · exact lb_11
  · exact lb_8
theorem sub_39 : ∀ b ∈ bds_39, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_7 (Nat.sub p 224)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 228 bds_39 (dagTraceF m_39 s_39 7 f_39) (cur_39 0) s_39 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 228 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := nj_39_7
theorem lb_39 : LowerBin m_39 s_39 g_39 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def g_40 : Nat := 0x111715371117173f
def ep_40 : Nat := 0x20800000420000006280006002200060028000604040006060c11121032111212301114150411141400
theorem epk_40 : ep_40 = edgePack fullMask g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 8, g_31), (m_34, s_34, 8, g_34), (m_35, s_35, 7, g_35), (m_39, s_39, 8, g_39), (m_38, s_38, 8, g_38), (m_37, s_37, 7, g_37), (m_32, s_32, 6, g_32), (m_33, s_33, 6, g_33), (m_29, s_29, 5, g_29), (m_36, s_36, 6, g_36), (m_14, s_14, 5, g_14), (m_20, s_20, 7, g_20), (m_19, s_19, 5, g_19), (m_23, s_23, 7, g_23), (m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0), (m_10, s_10, 4, g_10), (m_16, s_16, 5, g_16), (m_7, s_7, 4, g_7), (m_13, s_13, 5, g_13), (m_28, s_28, 5, g_28), (m_30, s_30, 5, g_30), (m_18, s_18, 5, g_18), (m_26, s_26, 5, g_26), (m_15, s_15, 5, g_15), (m_9, s_9, 4, g_9), (m_17, s_17, 5, g_17), (m_11, s_11, 4, g_11), (m_24, s_24, 5, g_24), (m_8, s_8, 4, g_8), (m_6, s_6, 4, g_6), (m_21, s_21, 5, g_21), (m_25, s_25, 5, g_25), (m_27, s_27, 5, g_27), (m_22, s_22, 5, g_22), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_4, s_4, 4, g_4)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_31
  · exact lb_34
  · exact lb_35
  · exact lb_39
  · exact lb_38
  · exact lb_37
  · exact lb_32
  · exact lb_33
  · exact lb_29
  · exact lb_36
  · exact lb_14
  · exact lb_20
  · exact lb_19
  · exact lb_23
  · exact lb_12
  · exact lb_0
  · exact lb_10
  · exact lb_16
  · exact lb_7
  · exact lb_13
  · exact lb_28
  · exact lb_30
  · exact lb_18
  · exact lb_26
  · exact lb_15
  · exact lb_9
  · exact lb_17
  · exact lb_11
  · exact lb_24
  · exact lb_8
  · exact lb_6
  · exact lb_21
  · exact lb_25
  · exact lb_27
  · exact lb_22
  · exact lb_1
  · exact lb_2
  · exact lb_5
  · exact lb_4
theorem sub_40 : ∀ b ∈ bds_40, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf101df0fbc0f741ee03d61b9077200e305bb2f1b75cdaacb5368e4e7c98189a6f47dbabb740679ccf019a12fce5e84bb095879fae2e4430b00378001 0xe1a801e25c0364a001609001d2a003c500386c00529a00d93001a25401105001609001eb7014c6a0298d00671880fa3000cb4d0334d20749840c92080e9320090d204216402c2680884102e6d8052d9001eb7019a6e0294cc058938075230199420090d203e1640441480582501f02205317c0a62d814c570298a603ed6c07da980fb4b01f68604297c0652d810a570194a604293c06525810a4701948603e8fc0651980395b00b29e01652c044a500594700b28c01650c02c9f80593e00b2660224c802c9780592b01125401649c02c930059230070b602213c044258088470110860220fc0441980882f01105602209c04411803d6e01f6d203ed840852a80496a0092d2016564044ac00594e00b29a016514044a100592e0112440521b80243500b8660110c401611802c2280f83e0110640320b80441100581e01103a00f5b807db480fb610214aa0125a402cac80594d01129401651802ca280593e0112640224a802c9300e86e0090d402e1980443100584e00b09a03e0f80441900c82e0110440160780440e803c5e09e6be052d6c0a5ab84d3530294b60349642492983b2510724760a88cc0ccaf81495b0292ae06654c130a282113f0332760604dc0cc9981512f03324601216c0242c81404900b07e04c0ec02c1b81203300b05e03e08c02c0f81981b00b02e06604c056b280ac6501549a0529240952280aa4100747a032524054a080584d0110920161140442080f8310090420161b0056b700ac590254da0529a409532814a6100747a0325a4064b080f86e00b0da0161b00443480586501e0c40221840943000f83100904204a9540a527814a4b02948e05290c0a51e81994f03329606651c0cca181492f02925605249c0a49180584f01f09601611c07c2180582f01705602e0a80241480482800b04e03e0980241180482100b03e03e06c02c0b80f8130258bc04ad7c095ad812b570256a604a57c094ad8129570252a60204fc0cc9d80513703326602e14c0442880583f01f0760160dc07c1980581f01f03601605c07c0980b46d0158c204a9b40a530803a3d03329405248802c3680586c0110c204a18007c1880482100b03a04a0e002c1a0094660158bc0669a804133014a4902548a00e8f4054ad00884902509001611402c2201083100904204a9300a520012c6803d8c00195a80662e819a6a00a4cc04a9740952e014a510294a000e8f40ccb500a94200b0ba0221440841880482101f8b603f15c07dad80fb5702569e04ad2c095a3812b430194b603e95c0852780ca4b02148e03290c0851f80ca3b02146e0328cc02cad80895a00b2ae01655802ca780594e00b29601651c02ca18089420072660164bc02c9700592b00b24e01648c0449100885b0110ae02213c0442580884701108600e0cc0441780882b01104e02208c0822d80e4570294b60349680952b80c25602549e05292c09523814a4300747a06656c050ab80714f03329601051c0cca181492f02525604a49c0a49180f85b00b0ae01613c0942580584702508600c0c40241180482100b03e04a06c02c0b8128131d08b636d15c6c1ad8d434b1886862f496c5892b8a724f13649623491c4012187623f0c846618c56c02cab80594f0c229601651c2f0a180593f0ba2660164bc2d0958059270a224600e16c01c2d0038570220ac00e13c01c2580384700708600e0fc0101f00383300706400e0bc01c1580382700704600e07c0240f00381da0e8b737115e5e9adcaf34b9106871f496e2e12bc4b24f86a49705c91df7121bdb23f6f6466da856da28abb3614f638296c4051d758a1ace13f54e266a504bd32895a3e12735024600e16cbe02d0048572b20ac01213c01c258048470070860120fc9f81f0038331ea0640120bc01c1580482700704601207c7500f00381b00902e00e04c0080900003f 15 32767 6 63 11 2047 23 8388607
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa83538688b11a870bbc1c8ae407203331942c436202f11780b06570ab81506a2339c1c04e006841fa8d906c03411620340180006 0x211aa03a6482498664a1f892128283349852d00cca0199200b078360c1a9a14824f8c4970c91df12194a3d4a29e6652ce8a39994333262f44bccc95bc127332461613c7c25858471f086160f46c15888290b03e3e06c2c0b8f813110900f5b875a13a26e1d4d45299875310ea3d522aa324a46490848691f0b2160b444148582511042529a0a532302541d46816091b9a6b6345644aa528e8a51b0c92919242160b570150f8260b04a160901e2c03a5419250220a191a80ea3c5a0503e0901e2c83c51604843a8e8442c888510b048b8d81692a05824078bc42514442483d6e706c4d4d8075a53426e294d4529999931312555e4a83a8f538aa8c92919242121a47c2c8582d58054220a558140f8260b04a1609044108c920504d8324a0841405824078a266d3ca5a594b47336865292ccd21a923b4e46666508cc9d19922110a21212c2c1f9083b0b06e420cc2c178f8230b03a90d20cc98128480b08890d801e2f12a59254a24a4881eb719b6e296cc32d38cd34a5261464726658874a519922090d242164441ca20380b06a160d1011c9b2311d28442164841d08839 13 8191 5 31 11 2047 19 524287
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc251a1429f049c8587aa8486840180087f81701f6f81601f529b2fc62d8422172181151914811382138007190602058105010500050001080081008000800001 0x7d6bc0ace3f1ac562d87c53196d642d9c3daf8cb5b216ae1ed4c85a78cb430b4d61699c2d2f85a5d0b4b6229682d2b85a560b4aa1693c2d2705a4311484168fc2d1d88a3a0b46e168d82d198796b112d42259ef8b30595f0b2bc1657444a79294e0f28622508449f8c93e0f276224dc3c99889320b25e164b844968386b070d40e19c90330385f070ba0e16c1c2b83855070a60e13c942703843070840e0fc1c1d83837070660e0bc24170382d0703e0e0741c0d838190702e0e0541c09838111fad63f59c65b58fb67216be32d6c85ab8cb5319682169ac453505a670b4cc1697c2d2f05a5b0b4ae1694c452905a4d0b47e168f82d1d85a370b466228c844b58896a112ce3e59844af8f95e112b62256844ab8f956112a6225482ca68893f1927c224ec449b88933112640e1ac1c35038671f0cc0e17c1c2d83857070a60e13418260383f070760e0dc1c198382f0905c0e0b41c0f8481e0703a120702d2e08a500f2b83255065b805a7c114e0325f034ba5c56bb6ace3f1ac962d92c5319684169ac453505a670b4cc1697c2d2f05a5b0b4ae1694c452905a4f0b486168f464b30c95e192ac325382c970386b070d40e19ccc330385f070b60e15c1c298384f2509c0e10c1c210383d0705e120b81c16838190702a229602d2a0795c112b03a5503ca80596c136e0169f045385817c0d2f01a5d044b8561640fac0235b8363687c690d8ca1f186b22a8fb691f6c23ed642d3489a591f47c328c82cac8894a0b28c164f844990592d0b24a0e1b41c3283861070aa661507c1f038320705a0e094240f0381d0b2d81f1aaa23307c5e0f8ba2ad243da089a590f4a2169242d208aa3e154641e5682cac859560b2a2165343ca5059460b28a164f844990386a330cc0e1341c24838451507c0e0c8240f0381d1dad41b598362f06c5d0d6b24ad442d2c85a510d492269042cae859550b292165041c350e8660d0bc0e174a42e03855070a40e1441c281283e07064120781c0ed956baeace3f1ac962d92c53136d626d6c4da990b4e1368632d082d3585a670b4be1696c452d05a570b4ac1694c2d2785a4e0b486229082d1f85a3d0b46a225ac44b508967aa2cc2257e98af0895b112b42255e90ab08953112a42253c94a70894311284164fc2c9f0593d070d60e1a81c3399866070be0e16c1c2b838530709e4a1381c21838420707e0e0f41c1a838330705e120b81c168381f0703a0e05c1c0a83813070231cd80952a088280b0480f5b8a6370ec6d296d43ada475b30eb611d68c3ad14a534cc261a04923a904ccb694965332aa3252464a08e93933262121a4a42c88849826c00f5b8763694c6a298cc3b19475b70eb6d2969c52d34a534cb2619c472cc8c4a4b499961332aa66524cca08c93919262121a4a42ca383a110728e0e239ac413481d4a80f5ba623694c69298cb2d184a5b514b68706852893875250ea4666484528f4ccb694969292ca66584ccaa99931192523248424348f8590b07a220a5b9a814b400b0691c9322ab414b506c6810890220ae199500b0b836142009240244 16 65535 7 127 11 2047 19 524287
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8442c0639ff08f692760ab9c29cc04e00c68ceb34259902cb826286af0497800b50e5a40aac4d5600aa024f8b23c811e008f0046821fe6cbe823ec11ac90354418040018 0x8dbe06b74194e0165f084b806c6d0f8d21b1943e308596d112d21659444b08386d070d20e1941c308481e0703a165b044b003868290c81f1abe2330594d11292165143ca08386a2c0cc0e1341c2503849070901e1181c229484407082120781c0e8ed6a0dacc3a9a8352906a420d2bc165742cae069590b2aa1a54844a888950070d43a1981c2e83859070aa0e144240f0381d1d6ac2a97855290ca350b26a224a44490838350903c0e07444b0198540d6ac2a9abc1330aa3511252224841c3519866070542a098240f0381dfead7f959fe9b37b35ef46ade49abb9290f96b0b2ce1657c84ad85957212a6224e42c9a90921070d60e1a81c3395066070be0e16c1c2b83853070720e0d41c0f8481e0703a26d403d360ea640f4b826960752a07a50d02501649338940596c112c1d11c04db87327c0d4f01a9d04d386e264d84b81a9502cbe10970cc2501649056308ca6d194943a91844b09296019262164b464950c9260b24a164901c2a998540705a0e094240f0381de08cc27178352d06a561948a2252494a40c93119254324981c35198660903c0e0743eb009d6e0d8da1f1a4363287c61dc8aa269642cb6889690b2ca225841c3683869070ca0e1841c2a998540903c0e0742cb6089600fad5b15983e356b4660f8bc1f1744d2c87a510b29a225242ca287941070d4661981c2e838550709a0e1241c22838410903c0e07476b506d661d8d41b198362f06c5d194d43a998352f06a4e0d4921a9084d208ca400b2ba1a5642caa88951070d43a198342f0385d290b80e1641c2a83852070a20e1401c26838450903c0e07739b009a60192d822583422de6457134b62692c4d218895b112ae2253c44a588947112860e16c1c2d03857330ac0e13c1c2583847070860e0bc1c118381f0703a0e06c1c0b8381507027d55af92b389b6b196d5c4d9b79af09b5b136a632d484d358ca6a194cfb4998652fea25e134b632968652be9256134a63294864b5859670b2be3256c2cab8c95319282164fc649c8993319262164bc2c968c92b19254224a72894059271924c164942c9209923112420e1ac1c3503867330cc0e17c1c2d83857070a60e0fc1c198382f0705a0e0ac1c14838270704a0e08c1c108381f0903c0e0747e2d8fc53216be32d6c85ab8cb531f69e32d0c2d3285a5f0b4b6229682d2b85a560b4a61693c2d2705a4311484168fc2d1d88a3a0b46e168d82d1985965112be3e57844ad8895a112ae3e55844a9889521129e3e53844a1889421127e324f8449d8893711266224c81c3294064070be0e16c1c2b838530709e3e1381c21838420707e0e0ec1c1b838330705e120b81c168381f0903c0e074240e06d6e0b8ca1b1547db48eb611f6b2269a44d30859690b2b20e1b41c3483865070c23e0f81c190481e0703a3b5ac36b38fc6b0d8b64b14c65b590b67216be1ad6c35ab8cb532169e32d0c2d3588a6a0b4ce169982d2f85a5e0b4ba1695c2d2a85a53114a41693c2d2185a3f0b47c168ec2d1b85a33114641a5ac44b508967c42cc1655c2cab059551129e4a53834a1889421127e324f8349d889370d266224c82c978592e1125a0e1ac1c3503867260cc0e17c1c2e8385b070ae0e1541c298384f2509c0e10c1c210383f070760e0dc1c198382f0905c0e0b41c0f8381d070360e0641c0b83815070260e0442d3e0f97c0fadc171a43e2c8fb691f6c2269a44d3090a550b2d21656444a5059460b27c224c8449505926070da0e1a41c32838611f07c0e0c8240f0381d 17 131071 7 127 11 2047 19 524287
def cc_40_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8300bec59d04cc5465d0b2e6056a12b30458c1ac00d5b0aa01b4ec2a72092d18958243ce1d09ce30a6c0b338518038bd065c0525d092a0891083b9a1bc409298038c0003 0x1985406c5a9f36a11b6606b4d0ca6a9e2660aa5e0aa5209a4107a310593d0893905935089310386a198660383d0383903835038310481e0381d0ec5b06c5712b5b06b4b12b4309a5b03a4b09a4309a330895b089570594f06947089430893f089330892f089230385b0385a03857198560384f0384b03847038430383f1283e03833038320382f038230381f0381d0381b0381703815038130ed6b06d67a646b06c5ba445309b6b0cb6aa3366a235e09b530cb5209b4306a6b0ca6a0ca67a02660ca4f9d24e06a430ca4209a3f0ca3e0ca3d0c96b059670595f0695b059570c9530594f0c9430593f099330592f0592d0c92b0c92a089299c128059270c926059250592406923089210386b0386a03867198660385f0385b03857038530384f1984e03843038420383f038330382f0382d0382b03829038270382503823038210381f0481e0381d06d6506c5a993690eb4997341109690594d0894905945089410e84e0384d1484c03849038450384203841038400603e038320481e0381d10938996780fb6c9736010938059341e86c038601983c0383008938059341483c038301486c038601a05408a3c1482c0382010a4c03a3c10838148340482806c5a9736a9636606b5a9126a0aa52109410593d1093a0893908938951360593505934089310386a190669403e0383d1483c03839038350383203831038300481e0381d11b6c10938059348f06c03860059341483c09c5d913510ca5d07a4e07a420595d0385d1985c1983e038320481e0381d108280582410c5b14c5a10c5710c560eb5b06b5706b4f03b4b03b4703b431ea5b10a4b10a4910a4314a4106a3b8f2331995a1085b0585704843048410583f0683b05837108330582f108239a56a0ec6b06c670cc5d9836b9335106b4b923439026a892421096b059670595d089510594f0694b05947109430593f109330386b0386a03867180660385d8e05c03851038500384f0384b03847038430383f0403e03833038320381f0481e0381d18a7c0597c10970038281e8248525c8424c07a480fa4407a4010948059441984c03840038281e8241094a0c9460385a0e8561984e038420a82e038220481e0381d06c5d0ab5107a6a0ea6607a5d8a25c0386a0e8660a83e038320382a078260481e0381d0384003838148340596c0386819864198540481407d6e07c59843698836106a6909a590ca4a0ea467823e0ca320c96e0596d0596c0896905965871620896108960059550386d0386a03869038681986603865148640386103855198541983e038320481e0381d059341983c08938059341483c038308546a07c528436a0ab6607b4d09a4106a310594d0593d0893905935089310386a198660384d1984c0a83e0383d1483c03839038350383203831038300481e0381d0ab4a1e95a1e9561493d0d81a088190a8160881107c5b1ec571eb5b0ab4b07b4309a5b09a4b03a4309a331495b1e95a14957149560394b03947039431493f1493e14933821320992f039230c85b058570584f0c84b05847078430583f0c8330582f098230581f0481b04819058170c8130481107d6b8c5678b46b0ac5b07c5309b6b09b5b0cb5a893567734e09b430cb4207a6b0ca6a0ca67862660aa4f8324e07a430ca4209a3f0ca3e0ca3d0c96b059670595f0c95b05957079530594f0c9430593f099330592f0592d0c92b08929059270592507923089210386b0386a03867198660385f0385b03857038530384f1984e03843038420383f038330382f0382d0382b0382a0382903828038270c826038258102403823038210381f0481e0381d07b5c0eb540aa50 17 131071 7 127 11 2047 20 1048575
def cc_40_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xcfa161fabe152d498371e4a2c445418a03110e200c10c772ccc8990230c558a4a8254c1290248288e08e4e12e720163c106e289910c1c170404a8002 0x7b5e06b5a06b5607b5209b4d09a410593d0893905935089310383d0383903835038310481e0381dc345bc245309b5b0cb5a9035609b537934e09b430cb420ca5fc125e09a5b0ca5a0ca57bf25609a530ca520ca4fbe24e09a430ca420595f0c95b059570c9530594f0c9430593f0593d05935099330592f0592d0c92b08929059270592509923089210385f0385b03857038530384f1984e03843038420383f0383d03835038330382f0382d0382b03829038270382503823038210381f0481e0381d0893805934bc35906b5106b49b73410595d08959059550695106949109410385d03859038550385103849038410b03e038320481e0381d0ab5907b510ab4907b4107a5a07a4a0aa3210959079510594d08949059450794103859038510384d0384a0384903848078460384514844038410a83e038320481e0381db645207b5e06b5a06b5607b520f9410593d08939059350893103841038400383d0383903835038310481e0381d06d7c0ad700ab7c06b700ca300597c129702906410938109380595c089502806407d60b757c07d70b6470b537c07b70b43640ca380597c1297010938059342706412b4b12b4312a320894f0894b08947089430893f089330592d038550384f0384b03847038430383f1283e03833038320382d0381f0381dbb46dba461b9361b834bb3343a324a712320596d0596c08961b21600594f1094b05947109430593f0f9330592d0386d0386103855260540384f0384b03847038430383f0a03e03833038320382d0381f0481e0381d0595c089500385814854b047c0597c10970a91480594407c6907c59ab36918b610ea4a702320596d0896905965089610386d0386903865038610903e038320481e0381dac458ab3580fb54129580595410938059341983c0383010938038300893805934ac46a07c52ab36a0ab6607b52109410593d0893905935089310386a2306603841038400383d0383903835038310481e0381d0c96c0896007c5ba945712b5b0ab4b07b4312a320895b089570794f0894b05947079430893f089330385b0385a03857220560384f0384b03847038430383f1283e03833038320381f0381d07d6baf567ae4660cc5ead36b0ab5b07b53aa349a225a6f2321096b059670595f1095b059570795308949a814805945059440593f109330386b0386a03867210660385f0385b038570385303849038450383f0703e03833038320381f0481e0381da12749f24c06a480fa4406a40109480594412928059241984c0384008938059341483c03830a52441094805944129280592407c610ca6d9e23e0ca320592d0c92a0c926059250592403855198541983e038320382d038250481e0381d0ec6606c5e06a458a2440aa3e06a320692a069260386a0e8660a83e038320481e0381d1983c06d6e06c559f3690eb61a135907a6909a590596d0896905965089610386d03869038650386103855198541983e038320481e0381d0893805934 15 32767 6 63 11 2047 20 1048575
def cc_40_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x97c14984e2b42f5417746b8075817eba0d57caaa239137c87053e4a9e814e2246d0835821a808ce0c668133401744cb8044ba125411044c41821e050d438346c16080016 0x38281e82406d6e06c5906b69df36110a6d06a6906a65de2610596e0596d0596c0386d0386903865038610f03e038320381d0381506b4b12b4310a4f06a4b06a4710a4310a3f10a330594f0893f089330892f0892b08927089230384f0384b03847038430383f1283e03833038320382f0382b03827038230381f0381d0381b038170381503813e756ee745906b6bd6369e6363e536106b4bd3343e426f06a6b0ca6906a67e32630ca61af24f06a4b06a478c2437e23f722330596fe116e0596d0596c0696b089690596705965e0163dd16208961dc1600594f0694b05947601430593f0f9330592f5b12b05927571230386f0386d0386b03869038670386503863038610384f0384b03847038430383f0e03e03833038320382f0382b03827038230381f0481e0381d0ac6a0ac5a0ab6d06b6a06b660fb6506b5a0f93a0f9360f83e038320481e0381d10a4f10a4b10a4710a430894f0894b08947089430892f0892b08927089230384f0384b03847038430382f0382b03827038230381f0381d0381b0381a0381708816038150481403813da569d745a0fb5f0fb5e0fb5bd635a0fb570fb560fb53d2352ad25fa625b982578b2530fa3f0fa3b0ca390fa370fa330ca310595f0f95b059570f9530593f0593d0f93b0f93a08939d9138059370f93605935059340f933089310592f0f92b059270f9230385f0385b03857038530383f0f83e0383d0d03c0383b038390383703835038330383203831038300382f0382b03827038230381f0481e0381d0ad690ac6507b5e0fb5d0eb5507b5207b4a0f93a0f9360f83e038320481e0381d06d6906b6506b5606b5506b4d09a3906a310593d0693a0893908938069360593505934069310383d0383903835038310481e0381d06d6e06c5509a6909a610596d0896905965089610386d0386903865038610481e0381d0ad6b06d67d746acf45206b6bd636a0ab67d5366cf34dc326bb82670aa5f06a5b06a570aa5306a3f0aa3b0ca390aa3706a330ca310f96b059670595f0695b059570a9530593f0593d0a93b08939059370593506933089310592f1292b05927129230386b0386a03867390660385f0385b03857038530383f0383d0383b03839038370383503833038310382f0382b03827038230381f0481e0381d0fb7c0597c12970c81380593407c5a07b6507b5e07b5d07b4d09a3907a310593d0793a0893908938079360593505934079310383d0383903835038310481e0381d07b680eb4ccb1380f9343106407d6e07c590eb4a09a6909a61b42550596d0896905965089610386d038690386503861038552f0540481e0381d07b6a0eb660793a079360386a0e8660481e0381d07b4c07b40ca1480c944108281482409b4c07a3010938c6134cd04c038402d05407c5a07b6acb36607b4d07a3dca23910a3507a310593605935059340386a2c0660383d0383903835038310381d038150f96c0896007c5bc845710a5b10a5707a4f10a4b10a4707a430895b08957059470892f0892b08927089230385b0385a038572b0560384f0384b03847038430382f0382b03827038230381f0381d0381b0381703815038131483c0383007c5a07a6a0fa6607a4d05a3e07a3d08a3c0792d0c929c6125079210386a0f8660583e0383d0382d03829038250382107d6bd3567cf45a07b6bd236ad1367d0366cf34dc226bb326707a5fa425b9225707a5307a3fce23b0ca39cc23707a330ca310f96b059670595f1295b05957079530593f0593d1293bc913a08939c713805937c5136059350593407933089310592f1292b05927129230386b0386a038672a0660385f0385b03857038530383f0383d0383b03839038370383503833038310382f0382b03827038230381f0481e0381d09b4006a4c09a480aa4406a4009b4807a4c09a4818a4407a40109480594407c5e07c5d0ab4907b4107a5a09a5907a5607a5107a460aa3e0aa320594d0794a0894908948079460594505944079410384d0384903845038410a83e038320481e0381d08938059341483c0383006c5e06c5d06b59c035106a4909a410595d0695905955089510685e0385d1485c03859038550385203851038501983e038320481e0381d 17 131071 7 127 11 2047 20 1048575
def cc_40_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd426e8077401b589dac06d20b55299d1bc11b5be96b94d3bc2968ec669e0d4ce2c85da7a4f3cff505d45239610038427c1d080d428444c1e080c06060000a4c01080001 0x795c044ac03a5500f2a0fa1647ea38026dc00b4f808a707e0be01a5e00d2e8089707c8b201f581f46c008d6e0363681f1a40d8ca07c617ca2a8169a4134b20895902c96816494070da0386901c3280e184070aa0d85401c1e822078070240ed6a036b301b1780d8ba05a5902d2881a924134820595d02caa81a524112820386a06c3301a178070ba0d85c01c2c80e154070a40385101c2800e1340708a0383d0440f00e049fcad6fb56704db5826d6c136a608a6b02d3381697c114b605a57045298168fc0b47a05a35044b58465a8232cef816608caf82a578112b61195a08cabbdc558112a60a95202c9f8164f80b27a0386b01c3500e19c1b0cc0385f01c2d80e15c070a60384d01c1f80e0cc0705e0882e01c1580e09c070460382201c0f80e074070360381901c0b80e05407026038119f22dcb515e564b72325790127c7492e3448f162438a0adc4855e2229f0e14b868a3c2850e1225f0212b7f893bd848c070b60385a01c2b8361580709e0384b01c2380e10c0707a0382f01c1580e09c070460381f06c0f00e06c0702e0381301c0901f5ac17ace0bc660662f02edac156b607b5306da487e9681b4640b96b02cb381657c212b60595703ca98225240b28a0593f06c998121ac090d40486705c3301217c090b604857024298121240908a0483f06c1f0120cc090640482d01c0f80e0780703a0bd6b036b382f1ac0d8b60dc5304db582eda8176cc1fb5e04da9832d481368606a6b05d3502e99c174cc0ca4f06d2701a90c1948409a3f0651f0328f4172d60596702caf81a56c0b2ae0c95302ca783250c0b27e0993302c978164b4192560892902c938164940d24608921024358121a8090ce0b8660242f81216c090ae048530242783613809086048420241f8120cc0905e0482d024158120a40904e04825024118120840703e0381e01c0e82f16c178b40bc5705e2b02ed6c0d6ae06b4f025a5812d1c096860ba5b06d258369241b4860da410351d8368cc172b41f93205c2d81615c070860384102c1f81a0ec0b06e1083302c1783608c17ad40bc6b03633833174176d60db51035a5836d0c174d41fa4205cb581659c0b2ba0895102ca781a52c0b28e1094302c9f8364cc090d60486a0243382e198090baf205c024288121400909e0484b0242381210c0907e0d83e024198120c80703e0381e01c0e81f16c178ae0bb5b055a581ed0c134b609a4b025218268cc172b60b95a05cab82e5580929604947024a18364fc1b27c0d93306c990264bc092460b85b02c2b81613c190960584703c218160fc190660582f04c1181607c070360381902c0b83204c0702207d6b05eb382f1ac158b607c5304db5826d6c196b41fb5606da7026d0c1968407a6b05d3502e99c174cc0aa4f06d2701e90c1948409a3f0651f0328f4172d60596702caf83256c0b2ae0795302ca783250c0b27e0993302c978164b4192560892902c938164940f24608921024358121a8090ce0b8660242f81216c090ae048530242783613809086048420241f8120f40906a04833024178120b4090560482a024148120a00904e0c82602412bc0090090460482101c0f80e0780703a0bd6b036b382f1ac0d8b60dc5305db582ed9c216be06b5b035ab832d4c1b69e0cb4302d358229a80b4ce05a6602d2f8169780b4ba05a5702d2a81694c114a405a4f02d218168fc0b47605a3702d198125ac092d40496705cb301257c092ba0495b024ab812554092a60494f06ca701250c092840493f0249d8124dc092660392f01c9700e4b40d0d60886a0443382e1980b0ae0585602c2a82213c1b09c06843044210220fc1907c0683b0441b81a0cc110640582f02c170220b40903e0481e01c0d80e0680902e03816024098120480fad60bd6705e3582b16c0f8a60bb6b05db381ed7c196b610b5703da9836d3c1968605a6b02d3381697c0b4ba05a5b0452d01695c0b4ac05a5502d278169380b48608a4202d1f8168ec0b46e05a33024b58125a8092ce0b966024af812574092b604957024aa81254c0929e0d94e024a18125080927e0493b0249b8124cc0725e0392e01c9681e1ac110d40886705c3301617c0b0bc0585d044278361380f086088420441f8320f80f0760883703c198220c80b05e0582e0441681207c0903c0381b01c0d01205c0702c048130240902f5ac17ace0bc6b06e2d83714c1968405a6b0453501699c0b4cc05a5f02d2d81695c0b4a605a4f02d218168f4092d60496a024b382e598092be0495b024ab81254c0929e0d94e024a18125080927a0392f01c9700e4b4170cc0c85e0642b0321380b05c0481e01c0b02f5ac17ace0bc6b06e2d83714c136d609b5b04da9836d38136860cb4202d3581699c0b4be05a5b02d2b81694c0b49e05a4e02d218229080b47e05a3d02d1a8168d0092d60496a024b382e598092be0495b024ab81254c0929e0d94e024a18125080927e0493d0249a8124cc0725e0392e01c968221ac110d40886705c3302217c450bc0885b0442d02215c3f0ac088530442902213c1b09c08843044210160fc0b07c0583d01c0d80e0680902e0381602409812048178b60bc5705dad836d2c1b6860ba5b05d2bbd093de6496f1247779218368fc1b4660b95b02cab81653ddc29605947768a18164fc1b2660592f7609581649dd62460485b0242d01215c170ac0484f0242581211c090860483f06c1f0120cc090640482f0241581209c090460381f01c0f00e0740f8a407b4d04d1c8268c40b27a0893902c9a8224c40707a0383901c1a80e0c40903c0381d73ab2b9d195b46d20ab5b03da982ad2dd269207b43691a081e97c1d4b60ea5703d2981e93c1d4960ca490752381e90c194827f23f3a91981657c1d2b60595703ca981653c0b29a0e94b044a481651c0b28a07943044a08164fc1f2660592f2e09581649cb22460385f01c2d80e15c070a60384f01c2680e12c070920384701c2280e10c070820383f0801f00e0cc070640382f01c1580e09c070460381f0240f00e0740d6d20ab61034b701a5881507c038320240f00e07415cf806c7807cbe37c5c0070800ad690362d01ad34e848209a3904d1883e5040b27a0893902c9a8224c4070820384001c1e80e0e40706a038310240f00e07413cf806a78710be0425c00d6f006b74064be3785c0070501e824036b70175b411ad806c6e035a481a9a41f4c2e216d034b481a594192c20386d01c3480e194070c20585601c2a83e0b80704405a7c0353c0169d00b2f803840 17 131071 7 127 11 2047 21 2097151
def cc_40_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf587f3ce38c25c208d8d0ebe1356139e1ac09d5aeae9a7b451093ddc17120114f98e6c612d719582693b13961152f0a704538028c213a188f1c3e1317100905024480024 0x6d6e0362a81e9a4134b20596d044b4816594112c20386d01c3480e194070c20383d06c0f00e04815ad606d6704db5846daa3e6cc0ab5e04da982ad480d4d611a6a07533c789981347e0aa3e0551e86e5ac192ce0a95f034ad81a55c152a60993f04c9981a4bc0b25a0c92b0949483249c0b24a0692308c9080e1ac070d40386706c3300e17c070b60385701c2980e1340707e0383301c1780e0b4070560382901c1380e094070460382101c0f836078070360381701c0980e0480daca06c5a084b48165341129205945044a08361380709a0d84c01c2480e114070840384101c2000e0f41b03c0381204e2e8469740f49c07a4202cae80e0f41b03c038128e2b502b1ac0d8ce11c5d8d93502a908212d61b96702cae84a5441529e0694b034a382a50c070d60386a01c33836198070ba0d85c01c2880e1400709e0384b01c2380e10c0707a0381f06c0f00e06c0702e0381301c0900e1a01b0c80d8540241a01f164070aa0383d01c1d02e0d80706a0483406c0f00e0480fadc07c598c9b1460d800d4d209a590552502a9180b2da0896902cb2822584192aa0386d01c3500e1a4070d00d86601c32836190070c20385506c2a00e0f41b03c0381203eb582b59c136d609b5b055ad02ad580f4d60aa6a05533c5c9981347e11a3e0551e86e5ac192ce0795f054ad82a55c0f2a60993f04c9981e4bc0b25a0a92b0949482a49c0b24a079230549080e1ac070d40386706c3300e17c070b60385701c2980e1340707e0383301c1780e0b4070560382a01c1480e0a00704e0a82601c12836090070460382101c0f836078070360381701c0980e0481f69e0fb4b07da383ed0c2149e1ba4b0852386e90c1f47e0fa3b07d1b83e8cc0b29e0894b02ca382250c0b25e0892b02c9382248c0709e0384b01c2380e10c0707e0383d01c1d80e0e80706e0b83601c1a8120d0070660382f01c1580e09c070460381f0440f00e06c0702e0381301c09042d7c376b610b570dda98169940b4be08a5b0952d01695c1f4ac08a5302d1f8228ec2547405a3707d1b0228cc0b2ca0f95f054af02256c252b40f95707cab02254c152a40f94d8a8a603e4fc1f27c0893b07c9b8224cc232640385f01c2d80e15c070a60384d01c1f80e0ec0706e0383301c178220b8070560382701c1180e0880703e0881e01c0e836070070360381901c0b80e054070260381201c0880e0400b8ac05c5504d2c81a9440d4920ca4102cac8165340b28a0385d01c2c80e154070a20383d02c0f00e0480badc05c6f89a368171ac0b8d205c6702e3281718c158c205a6f02d358169a40b4ce05a6308d3086e93c194961ba47065218165640b29e0594b880a501651c0b28c0594302c978164ae0a2540592702c9301648c070de0586e01c368361b0070d60386901c3380e194070c60386201c3080e1800709e0384b01c2380e10c0707a0382f01c1580e09c070460381f02c0f00e06c0702e0381301c0901f5ac15ace05c6b02e3501719c1f8cc05c5f0562f017174194d60fa6703d2f82a96c154ae07a5302d2781692c2349205a4702d218169040b2d60596702cad82a5680b2b20595702cab01654c0b2a20594702ca30165140b25e0592b02c9381648c070d60386a01c33836198070be0385b01c2b80e14c0709e0384d01c2580e128070920384801c238161180708a0d84401c2180e1040707a0382f01c1580e09c070460381f02c0f00e06c0702e0381301c090175b80b8d207c6102cb703a5b40b28c0594502c3700e1880707a06d6e02e3281b154134d209a6103cb4822564070da0386901c3280e1840707a0881e01c0902b5ac0dace1bb6b085b382ad7c0d6b606b57055a98229ac254d405a678813301697c154bc05a5d02d2b816954114a60aa5202d1f8228ec0b46e08a33034b584a5a81d2cf0f16602cab8165580b2aa1093f08c9f01a4ec2126e0693308c990224bc1525c0a92d01c3580e1a8070ce0d86601c2f80e16c070ae0385301c2680e0fc070760383701c1980e0bc1105c0382b01c1380e08c070440381f01c0e80e06c070320381701c0a80e04c0702205d6b07eb501759c0bacc0ac6b0363381717c0b8bc12c5d0653583e99c0b4be05a5b02d2c81695c0b4a611a510552781a92c0d48e0aa4302cb583e5a80b2ce0596602caf8165780b2ba0594f02ca701652c0b29205943054a10165040b25e0592b02c9381648c070d60386a01c33836198070be0585e01c2e836170070b60385901c2b80e154070a60385201c2880e1400709e0384b01c2380e10c0707a0382f01c1580e09c070460381f02c0f00e06c0702e0381301c0901f5b80b8d207c5904d34826984214aa06969044ac82a5281528c0386d01c3480e194070c20385506c2a00e0f41103c0381203e2d82b15c156b60ab5702da186e96c214ae07a4f0552582a91c0f4860aa3f0551d82a8dc154660895b02cab81653c1129605947044998164bc11256059270449180e16c070b40385706c2b00e13c070960384701c2180e0fc0707a0383b01c1b80e0d4070660382f01c1580e09c070460381f0440f00e06c0702e0381301c0901f5ac15ace1bb6b085b381ed7c156b60ab5703da98229ac0b4ce05a5f02d2e82296c154b405a570552b0169540b47e08a3b02d1b8228cc0f2d60a96a054b3c305980b2be0595e02cae82a536162980a93f08c9f01e4ec1526e07933054990224bc2525c0a92d01c3580e1a8070ce0d86601c2f80e16c070ae0385301c2680e0fc070760383701c1980e0bc1105c0382b01c1380e08c070440381f01c0e80e06c070320381701c0a80e04c070220fd6b07eb3826dac1f6d40fb6604dad826d4c0b4d605a6a02d3383e9980b4be0aa5e02d2d8169680b4ae1ba5602d298169480b47e11a3e02d1e8165ac0b2ce0595f02cad81655c0b2a60593902c998164c4070d60386a01c33836198070be0385b01c2b80e14c0709a0383f01c1980e0bc0705a0382b01c1500e0a4070500382702c1300e0941b0480382301c1080e07c0b03c0381b01c0b80e04c070240795c064aa41d1c0196e00c97c034ba0175b80b2dc0c94602c3700e1880707a06c6d03e3481b1940f8c208969044ac8164b4070da0386901c3280e1840707a0881e01c0903b5a80dacc0e96a064b30165740d2b205955044a881a524112820386a06c3300e174070b20385501c2880e0f41103c03812842b5c1959c114d612a6a02d33c149980b4be08a5b02d2b82294c0b47b04166054af40c5582325c0386b01c3500e19c1b0cc0385f01c2d80e15c070a60384d01c178220b8070560382701c1180e0880703203815075b501a9a81d4cc0e96a02cb30165740b2aa0592d02c948164940b2420386a06c3300e1340705a0382901c1280e0840b03c0381207e2d83f15c1f6b40fa5b07d2b83e93c1f4960fa4707d2181656c1f2b40595702cab01653c0b2960594702ca18164c40b25e0385b01c2d00e15c1b0ac0384f01c2580e11c070860382f0241700e0b40703e0581e01c0d80e05c070260381207eb583f59c1f6d50135a055a9400d001f4d40596b07cb501659c0b2cc0595f02cad81655c0b2a60593d02c9080e1ac070d40386706c3300e17c070b60385701c2980e1340707a0d83c01c1880e0c00703e0581e01c0d80e05c0702603812 17 131071 7 127 11 2047 21 2097151
def cc_40_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb667594eb205640ac815512aa053c6a7814e064b4c9409107200a362c6818a8ae0d59a9a731469e8d011a0234044888318d6c14d8229c267c0ef8007 0x2b594158ca07a5f0552d82a95c0f4a607a4f055258469241548e07a430552081e57c152b60a95703ca981e53c0b29a0a94b094a482a51c0b28a07943054a083e4be102560f9277f09180e17c070b60385701c2980e13c0709a0384b01c2480e11c0708a0384301c2080e0f40705e0382b01c1380e08c0703e0d81e01c0d80e05c0702603812036b702b5b00d8b33326d0353481a996624c20f96d034b481a5965e2c20386d01c3480e194070c20383d01c1a836078070240f94c9d0a0036130070800aa640552e4e04a01f248038280241202a570158b20aa4f0352581a91c154873c23f9d91dce48de6e4660a94f034a581a51c152860f93f9b09d83e4de6a2660f92f8389583e49dfa2460384f01c2580e11c070860383f01c1e80e0ec0706e0383501c1980e0bc070560382701c1180e07c1b03c0381b01c0b80e04c0702409e7c999b801a9e0070500d82498a3801ade00d6e80382806c1200e0825e8e006a780353a0165f0070400ad6e0562ccf4d8a686c13226f035358469a40d4cf3026308d3082a93c0d49606a470552183e5bc0b2da0696b094b481a59c0b2cb2e163094b082a53c0d29606947054a183e4be0c2560f9277d89180e1bc070da0386b01c3480e19c070ca0386301c3080e13c070960384701c2180e0f40705e0382b01c1380e08c0703e0d81e01c0d80e05c07026038120362f01b1740d49209a4102cae81a5640b2aa089510342f00e1741b0b80385901c2a80e148070a20385001c1e8360780702409b5b08dad46cd58136a611a5f0552f02696c234b411a579612b02694c154a40c95f0dcad83255c372a60993f07c9e83e4d4132660992f02c968324ac252520c92702c9282648c232420385f01c2d80e15c070a60384d01c1f80e0cc0705e0382d01c1580e0a40704e0382501c1180e0840703e0d81e01c0d80e05c070260381202cae8225640b2aa06951034a4842504070ba0385901c2a80e144070920384101c1e836078070252756807cae0425401b0b811b6408d1c0424e01f268038380241a4a4d3e5069726347929a183e53c212960f947084a183e4fc212760f9370849980e13c070960384701c2180e0fc0707a0381f06c0f00e06c0702e0381301c094a91b4158c3243608f9250165b4252c20f94f084a583e51c212860f92d01c3680e1840709e0384b01c2380e10c0707a0381f06c0f00e06c0702e0381301c0901f1a40f8b20aa4a02cb68225a40b2ca0896101c3680e1a4070ca0386101c1e8360780702407c5b0562b82ad6c156ae07b43084ad86e55c0f29e0a94b054a381e50c1527e0a93b0549b82a4cc070b60385a01c2b8361580709e0384b01c2380e10c0707e0383d01c0f836078070360381701c0980e0480fad60ad679123302b17a426900aa5a084b586e59c0f2be0a95b054ab81e54c252920594501c3580e1a8070ce0d86601c2f80e16c070ae0385301c2480e1140707a0381f06c0f00e06c0702e0381301c0901f1841d4da0592d02c9280e0f41b03c03812 15 32767 6 63 11 2047 21 2097151
def cc_40_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9500254009441a38b1864fe06a57de79dbb874259c0216ca6d95ba60c9561444fb152d2342324e8c035894c6202ce94a61b220f0818d1c08c5ca71445c4812104382da704ad80025 0xafa32578d70096a95d23804c9c0220e0098be03c5b01e2c81315c098a603c51b21afd8cd6ec26af5c353025a7812d2c0968e04b4306d2d83694c0949604a49025218369041b4760da3302cad81252c092860993b04c998364b8132460d9220242781213809096048490242381210c090840884102c1f8220ec0b06e0883302c178360b8110460882202c0f8160740b02a03d6e026378131ac098ce04c63025b5812da4096c60db6106da5836d0c094d604a6304d2582690c1b47c09a3306d190125bc092dc0496b024b481259c092c604962044b0d945800b29e0894b02ca382250c0b27e0d93e044998224c80b25e0592d02c928121bc090dc0486b0243501219c090cc0486302431022156b60a80884f1142702212c11094088470742302210c110840883f06c1f0220cc110640582f02c170160b4078bc04b5f025ad812d5c096a604a5b0252c81294c1b4a20da3b06d1981257c092b604957024a9dec4fef427778137bb0998364bc1b2460485f0242d812164090ae04853ba828dc80fee20776f037b68198360bc1b0476a01fb480dd9805eb402607d6b056b382f198158bc04a6b0253501299c174cc04a5f0252d81295c094a604a490252280e8f4152b40b86b05c3381e17c150b60a85703c298221240b08a0482f024158420a40904e048230241082b5ac0dace04b6b025b5012d9c176cc04b5f025ad812d5c096a603b4d04d3582e9a8174cc0aa5e04d2982a9480947604a33034b582e5a8172ce0b9660249f8124f8092760493a0249b8124d8092660493204c9782a4b81525a0b86b05c3382a17c0d0b606857054298120fc09076198390241b8120cc090620982f04c1181a07c0b03a0c81b0440c83205c0b02a068130440882b16c0d8ae0bb5b05dad02ed5c176ac04b4f035a5812d1c096860b85b05c2b82a13c0d09606847054218420fc21076088390841b8420cc110620bd6a0563581b19c238ba04a6b0253501299c174cc04a5dab12e012944094a004a4f0252581291c0948603a3d05cb502a508170d60b86702c2e8221441509e0684b0342382a10c0905e0482b0841481209c090460482103e2d82b15c176b60bb5a05dab82ed580969604b47025a182656c132960993b0249982e16c170ae0784f0542582a11c0f0860c83f0841d8220e41906e108330441882607c1302607d6b056b3812dac096d404b6705db3012d7c096b604b57025a980ed34134d609a5b0552d02a9580947604a3303cb582a5a8152ce0b9660249f8124f80927a0493c0249d8124e80926e049360549ad504d0092660493204c978464b81525a0b86b05c3381e17c150b60a85703c298120fc09076198390241b8120cc090620982f04c1181e07c0b03a0a81b0440c82a05c0b02a078130440882f16c178b40bc5705e2b01ed6c156ae04b4f03da5812d1c096860b95b05cab84253c1929610947064a181e4fc152760a93703c9981616c0b0ae0484f024258121240b08e04843024208160ec150740583702c1b0160cc0b03e0581b02c0b81604c0fad60ad6702e358171a80b8ce0bc6602e2f8231780b8ba04a6b0253501299c174cc04a5f0252d81295c094a604a4f0252681292c0949404a490252401291c0b48c04a45a912201290c0948203a3d05cb582e59c0f2be0a95b054ab81e54c0b29e0594b08ca481651c0b28605941024978124ac0924e0492302c3581619c0b0b60a85a02c2c81615c0b0ac0585302c2881611c0b08c05845024178120ac0b05204827024118120840b03e0581b02c0b81604c15ad606d67025b5812da8096ce0bb66025af812d6c096ae04b5301da682e9ac174ce0aa5f0352d81a95c154a604a3f0251d8128dc094660896b044b501659c172cc0595f054af0165740b2ae05955044a98225480927e0493b0249d0224e698270049370249b0124cc092620592f0449581649c112460686b0443502219c170cc0585702c2b0161540907e0483e0241d8120e80906e04836024198120c81105e1082e0341582209c0d046088220440f8220781103a0ac5b0362b82ed6c176b40bb5705dab012d3c0d69604b47025a182e56c172ae0a94f034a581a51c152861093f0649d8424dc192660585b02c2b81613c0b0960584302c1f8120ec0907204837024198120c40b03e0581b02c0b81604c0bad60bd6a02eb3817598158d606c6702e2f817178118ba04a6b0253501299c174cc04a5f02d2f0129769e4b804a5b0252c81295c094aa04a5302529012944094a004a4f0252581291c0948603a3d05cb582e59c0b2be0595b02cac81655c0b2a611951054a781a52c0d28e0a943024978124ac0924e0492302c3582e1a80b0ce0586602c2f8161780b0ba0584f02c2701612c0b09205843054210161040905e0482b024150160a696050048270241301208c090420581f02c0d81605c0b02607d6b056b3812dac096d404b6705db3012d7c096b604b57025a980ed34174d60ba6703d2f82a96c154ae07a530251f8128ec0946e04a33044b581659c0b2be0595d044ad8225680b2ae0a95602caa8124fc09276089390249b8124cc092620592f0449581649c112460786b0443502219c170cc0585f02c2f0161740907e0483e0241d8120e80906e04836024198120c81105e1082e03c1582209c0f046088220440f8220781103a0ac5b0362b82e96c174ae0aa4f0352581a91c154860895b044ad02255c172ac0894f044a681252c0d28e08945044a18224bc11256089270449181a16c110ae0584702c230161141105e0682b0441381a08c1103e0481b0240d01205c0902c0481302e2d81715c156b606b5702da7816d381169a0b95b05cab81653c0b2960594702ca182a4fc0d276069370549982216c170b40b85705c2b01613c0b09c1484d0541f81a0ec0906e088330640f82206c2102e0881305e2d82f15c174b60ba570852786692c2148e19a43044ad81655c0b29e0894ba60a501651e9628c0894302c978224ae8e25405927a109302248c110b60b85a05c2b82e1582909e0884b0a42382210c2105e0882b0841382208c0903e0481e0240e82f16c178ae0bb5b05dad02ed5c176ac10b4f085a5842d1c216860995b04ca582650c112760493302c2d81615c0b09e0584b02c2381610c0907e0483b0241c8120cc090620581305eb582f59c096d604b6a025b382ed98096be04b5b025ab812d4c0769a09a6b05d3502e998134b609a530251d8128cc0b2d60596a02cb382e5980b2be0a95e02cad8165680b2ae1095602ca98165480927e0493e0249e8124f0092760493a0249b8124d80b26b49134024998124c80b25e0892e02c968161ac0b0ce0585f02c2d81615c0b0a60483f0241d8160e40906e04833024188160a40b0460582105e2d82f15c3328c0885b0442d02215c170ac0884f0442582211c110860882d0240a82f5ac17ace04b6b025b5012d9c176cc04b5f025ad812d5c096a603b4d044b58225a80b2ce0b96602caf82256c0b2ae089530249f8124ec0927408939a389c0124dc0926c04933024988164b4170cc0a85e0cc2b0120f80906c0881e05e2d82f15c096b604b5a025ab82ed580969e04b4b025a3812d0c174b40b95b05cab83e53c1f2960f94707ca180e4ec072740393902c2d82e1680b0ae0585602c2781612c0b08e058430241f8120ec0907405839a181c0120dc0906c04833024188160840b03e0bc5b05e2b82e56c172b40b95705cab04253c2129610947084a180e4c40b0b60585702c2781612c0b08e0584302c0f81206c090320481702409812044176960bb4705d2502e52c1728e0f93f07c9d83e4dc1f2660884b05c2502e11c1708c1083f0441d8420dc110660581f05e2d82f15c3f4954323005cad02216c170b40b85705c2b04213c1109610847044218420b417ad60bd67025b5812da8096ce0bb66025af812d6c096ae04b5301da682e9a83f4b40aa52a29200128ea8847004a320251802e5a80b0d60b86a02c338161980b0be0585b02c2b81614c0907e0483b0241d0160e684070048370241b0120cc090620582d02c0882f5ac17ace04b6b025b5012d9c176cc04b5f025ad812d5c096a603b4d04d3582696c134a604a3b025198225ac0b2ce0595f044ad81655c112a60493f0249d8224e40926e04933024988164bc0b25a05925044358221a8110ce0b8660442f82a178110b60885a0442b87e158110a6088520241f8120f8090760483a0241b8120d8090660483202c178160b80b05a0bc5b05e2b81296c094b404a5705d2b01293c0949604a470252180e8f4172b60b957ac0a7d5c52eaa28f53143024978124ac0924e0492305c2d82e15ea209f5004ba7023d3410c0905e0482ba501481209c0904604821a400fd1806e8202f40013 18 262143 7 127 11 2047 21 2097151
def cc_40_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x84e65f6ba79095d4206e0e1ac97672818f1b5bd015ca552c8d3a2245724f5c038c94c1442b69c8b451f66c6f1d13efc401f0d458269d05884042401000040000e040086002000001 0x3e2f01f1741569207b4104d2c81e9440b49205a410551f02a8c8112b20795102ca68165141527c0a93201c3280e134070920384501c2082a0f8070640881e01c0907716c3b8a609b5b04da986ed38136861db4202d2f82296c0b4ae08a5302d278769381148615a4202d1f8168f40b46a1595fbf0af02256c1d2b415957074ab02254c2b2a41194f0eca702250c2b2840593f02c9f0164f4070ca0385f01c2d80e15c070a60384f05c2700e10c070840383f01c1980e0bc1105c0382b01c1380e08c070440381f01c0e80e06c070320381701c0a80e04c07023a634bd11a1e8093f3a4979b247cc921e588ff1a4678b14fc50a5e2051f0e2878613fc2899e104bf042577f127be89180e1540709e0384b01c2380e10c0707e0b83e01c1980e0c80705e0382b01c1380e08c0703e0b81e01c0d80e05c070260381201eb70131bc098d604c6702631812db8096cc17b4e025358129a4094c60da610552581e90c1b47204962074a5036488090de0486b0243481219c090c61086103c2783a12c1d08e078430441c8160d41b05e0d82301eb70131bc098dc04c6b0263381318c098c404b6b025b4812d8c1b6c206b4b06da18129ac094c60ea4e04d2183a908134660496f024b70125ac092d404967024b301258c092c40d93f06c9f01a4cc1b2640992f0bc9703a4b4090de0486b0243481219c090c6198610642781a12c0d08e0e8430641f8360cc1305e098230340f81607419036088190640b8160540d02608811025a781ad2c0968e04b430352583690c1b4760da3906d198368c41d2840e84f0342581a11c1d0861083f0841d8220e42106e10833044188360bc1b04603d6e026350131a0098c579460025b7812dac096ce04b63075a68129ac094d204a6306d308369040d4760da33074990121bc090d6048690243381218c210c20584d0442083a0fc0d07606837074198360bc1b04604b4f025a5812d1c1b4960da4906d218369041547607a33024a582650c13276099230642784212c110920c847084218221040f07e0e83b0641b81e0cc1905e0d82304c0f82604c07adc04c6f026370131ac098ce04c6302631012dac096d204b6306db082ad2c0f68604a6e0253581298c094c409a4b0752503a9181b47c09a3306d190125bc092dc1796dbb8b60125ac092d404967024b3012594092c804963024b102a4fc1b27c0793306c990264bc1d25c0e92d024378121ac090d204867024318661840f09e0e84b0642381e10c1907e0d83304c1782608c0f03e0581d0640d8220641902e0581503c098220441b6960db430852786692c2148e19a4306d1f8368cc0b29f7314e044a581651c112876e14202c9f8224cc0b25f6b12e0449581649c11247651220a42782212c2908e0884306c1f8360f8110660d832084178220ac2104e088230240f8120780903a04b4f025a5812d1c0f6860da4b06d2483690c1b4820aa3b03d1984253c1929610947064a181e4fc192760e93703c998364bc192460584f024258121240908e04843024208160ec0b06e0583302c1781608c0b03e0581b02c0b81604c0b69e08b4e02da682a92c0f48605a3b02d1981e53c192960e94703ca18164fc0b2761793902c9b8164cc0b2620d92f0649181213c110960e84703c218160dc0b06c1483506c178360b8110460d8220640f82206c2102e0881301eb70131bc098d604c6702631812dbc096dc05b6dba1b6012dac096d404b67025b3012d94096c804b63025b1016d3c1169c05b4d025358129a4094c60da610552581e90c0b4760da3902d198168c4092de0496b024b381258c0f29e0c94b074a381e50c0b27e0593b0bc9c8164dc0b2660593106c9783248c090de0486e024358121a4090ce0486302431016186e60c00584b074250161240b08e0584602c218161040b06e0583602c1a8160bc0b05c0582306c1101607c0b0360581702c0980f5b8098de04c6b0263381318c096d604b69025b1836d840d6960db43025378129ac094ce04a630752781a92c0d48e0ea4306d1f8368cc092de0496b024b481259c092c60896102ca783a5380b29a0594702ca282250c112840593f044998164bc1125605927044918121bc090dc0486b0243501219c090cc048630243101611c0b08c058450441f8360f80d06608832044178420b80d05608827034118220881103e0881e0440e812d3c0d69604b47025a181a92c1b4860da3b06d1c8368cc1b4620e94f034a581a51c192861093f0649d8424dc192660d92f0649181613c0b09c0584b02c2183a1080b07e0483b0241c8120dc090660483102c1781608c0b03e0581b02c0b81604c07adc04c6f026370131ac098d404c690263401319c098cc04c6302631017186e08c004b6f025b5812d9c096c605b4f02da7022d34094d604a69025318369840b49605a4902d218369040d4760da33024b78125ac092ce0496302ca781652c0b2920594702ca185e5041d27e0693b0349b8324cc1b25e0c923024378121ac090d204867024318161840b09e0584e02c268160fc0b07c0583b02c1c8160cc1d0640583102c1781608c0b03e0581b02c0b81604c1569607b4303d2783a92c1d48e07a4306d1f8368cc0f29e0894d044a582251c1128a049430449f8364f81126608932044978224ac1124e0892302c278161380b09a0883f03c198220bc2105c0782b0441381e08c110440881f0240d8120680902e048160240980f5b8098de04c6b0263381318c096d604b69025b1836d841569607b43025378129ac094ce04a6303d2783a92c1d48e07a4306d1f8368cc092de0496e024b58125a4092ce04963024b1022586dc2c00594f02ca682252c1129405947074a30165140b27e0d93e044998224c80b25e0892b02c9382248c090de0486e024358121a8090ce04866024318121880b09e0584e02c268220fc1b07c07833044190220bc2105c0782b0441381e08c110440881f0440f0220742169e10b4b085a3842d0c1b4960da4906d218369041b4760da33024a582250c132760993304c9181212c0909204847024218121040b07e0583b02c1b8160cc0b05e0582302c09836d2c1b68609a4b04d218268cc0b29e1094e02ca581651c0b2860594202c9f8164cc0b25e0892e02c9684213c1109610847044218360fc1b07c0883306c190120bc110460581702c0b04205407adc04c6f0263581319c098c604b6b025b4812d8c1b6c20db4b06da18129ac094c609a4b04d218268cc092de0496e02cb6db05b0092d60496a024b3812598092ca04964024b18125880b29e1094e02ca58165280b28e0e94602ca18165080b27e0d93e02c998164c80b25e0892e02c968121bc090dc0486b0243481219c090c60486202c30dac1800b09e0584b02c2381610c0b07e0583e02c198360c80b0520582302c1080f5b8098de04c6b0263381318c096d604b69025b1836d841b6960db4306d190125bc092d604969024b381258c112c20594f044a581651c112860593f044998164b4090dc048660cc2703a1181b07c0881e06da5836d0c2129e1094b084a384250c1b27e0d93e06c998364c80b09e0584b02c2381610c0b07e0583302c0f81206c090320481702409812044078bc04b5f025ad812d5c096a60495f024ad812564092ae0495307ca883e4fc1f2760f93707c9981217c090b6048590242b81214c0b0a20583f02c1d8160dc0b0660582102c0f81605c0b02603d6e026378131ac098ce04c63025b5812da4096c60db6106da5836d0c094d404a68025315a09801d49422a4206d1959c8c0090de0486b0243481219c090c60586102c2781612c0b08e0584302c1f8160cc0b05a0581106da5836d0c1349609a4306d1f0268cc1b4640894f044a582251c112860893f06c9f0224cc112640892f0449682249409246088550442788a1381109608847044218221081107e0883302c178160b80b05a0481b0240d01205c0902c04813b01a80131b0078c15f350b11300165800b0d960250 18 262143 7 127 11 2047 21 2097151
def cc_40_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf90a75cdb992bbca0d94a652f31a1f8889be8bdf402f113710fb78259e3ec90d6186aa4d4eeca5e330c46762037e657b889cc23f9d984f086783816144f87c4c213a0021 0x4da102a9380f4840592d044948164940f242038650542700e1080705a0382a01c1480e0a00f04c0382505c1200e0841703c038120362d83b14c1d6bc09b53075a9026d0c1d49f9f24e0352183a9081347f9e23e0751e83257c0d2b606957074a983253c372860993f04c9981a4bc0b25a0c92b0ac9483249c0b24a069230749080e194070be0385b01c2b80e14c0709e0b84e01c2180e1080707e0383301c1780e0b4070560382901c1380e094070460382101c0f82e078070360381701c0980e0480d8b406b5a055290425040b27a0893902c9a8224c4070ca0384d05c2602e0f80707a0b83c01c1c80e0d4070640383101c1802e078070240ec5dce1a881ad2c1d6860ea4202cae8565441d29e0694b034a383a50c3727e1093301c3280e174170b80385101c2800e13c070960384701c2180e0fc1707c0383301c1900e07c1703c0381b01c0b80e04c0702407c5203da68269040d4620c94d02c9e8224e40b26a0893101c3282a0f80707a0b83c01c1c80e0d4070640383101c1802e078070240ac5b03e29826d6c1d6b40eb56cb9a7026d0f266840aa4fcd12701e90f1c48409a3f0751f03a8f40f2be0e95b064ab81e54c1929e1b94304c9f8264cc0f25e0592d064958564a41924e0592503c91856484070ca0385f01c2d80e15c070a60384f05c2700e10c070840383f01c1980e0bc0705a0382b01c1500e0a4070500382705c1300e094170480382301c1080e07c1703c0381b01c0b80e04c070240594d044a48165140f2820386501c2680e128070920384803c2300e114170880384105c0f00e0480d6ac0aa350849482a484070ca0382a0541302e078070259835e075ab65c9481f2be1095b07cab84254c2b272059350dc9080e194070be0385b01c2b80e14c070720383501c0f82e078070360381701c0980e048138bc06a5a0352b654914252921093101c3282e0780702409b4d04d2e81a9680d4ac09a550752a01a8e8192820c93904c9880e194070740983605c0f00e048136c009a6803d3001a9500f8bc07c5d04d2c81e9440b29a0894902ca281e504070ca0384d01c2480e114070820b81e01c09026d400f4d806a5804d2802e1b0070c00385d01c2d012158070aa0b81e01c0901e9971e4c807a5e03d2e81e9341347c07a3d02c9681e4a8112521592803c930164940b2480792101c3280e0b4070540382901c1401e0980704a0b82401c1082e078070259435e04dad826d4f266a59225fc892f02696c1d4b5902570752b02694f1c4a40c95f0dcad83255c372a61b94104c9f8764e4132661d93104c978164b4192561592906493816494132461592101c3280e17c070b60385701c2980e0fc070660382f01c1680e0ac070520382701c1280e08c070420381f05c0f00e06c0702e0381301c0901ed780f6a40fb4e04da101e9780f4a40fa4e04d210168f80b47a0594e07ca10164f40b26a0592d02c9280e1941709c0384201c1680e0a40704a0382102c0f00e0480b8be15c5e02e2e82ad6c0f6a605b4b07da4816d0c0b68207a5f0652d83a95c0f4a605a4f02d25e309240b48e05a4302d2083e8fc194660595b074ad0165640b2ae0595602ca98165440b28e0594602ca28164fc0b27c0593307c990164bc0b2560592702c9180e194070be0385b01c2b80e14c0709e0384d01c2580e128070920384801c238161180708a0b84401c2180e1040707e0b83e01c1980e0c80705e0382b01c1380e08c0703e0581e01c0d80e05c07026038120362d83b14c1d6be06b5b035ab83ad4c2169e1bb4302d2f83a9780b4ba05a5702d2a82294c1d4a405a4f045218168fc1147605a370451981655c0b2ac05955074a78765380d2860e9420749f86e4f80d2760e9370349983a4c81125e1592e0749680e194070be0385b01c2b80e14c0709e0b84e01c2180e1080707e0383b01c1b80e0cc0705e0882e01c1580e09c070460382201c0f80e074070360381901c0b80e0540702603811035ad01ad581f69c09b420352d01a9581f49c09a4202d1f0168f40b27a0593502c96816494070ca0b84e01c2100e0f40706a0382d01c1480e094070420581e01c0901717c0b8bc0ec5d02dad816d640b6a60fb51035a583ad0c0b4be05a5b02d2c81695c0b4a7892510752781a92c0d48e0ca4307d1f8328cc0b2be0595e02cae81653c0b29c0594b02ca481650c1d2840594102c9f8164cc0b25e0592b02c9381648c070ca0385f02c2f00e174170b80385b01c2c80e15c070aa0385301c2900e144070a00384f01c2580e11c070860383f05c1f00e0cc070640382f01c1580e09c070460381f02c0f00e06c0702e0381301c0902b16c0f8a607b5f075ad83ad5c0f6a610b4f0dda181697c0b4ba08a5b0752d01695c1d4ac05a5502d278769381148615a4202d1f8228ec0b46e08a3302caf8165780b2ba0a94f0eca701e50c2b2841093f0dc9f01e4ec2126e079330ac990224bc1d25c0e92d01c3280e17c070b60385701c2980e13c1709c0384301c2100e0fc070760383701c1980e0bc1105c0382b01c1380e08c070440381f01c0e80e06c070320381701c0a80e04c0702205b5f0edaf016d6c0b6b405b57075ab016d4c0b6a405b4d0dd2f83296c374ae0ca5302d1f8168ec3b47205a3702d198168c40b2be0595e02cad81655c0b2a61d95202ca08164bc0b25c0592b02c9381648c3b2440386501c2f80e16c070ae0385301c1f80e0f4070760383a01c1c80e0e00706e0583601c1a82e0d0070660383101c1780e0ac0704e0382301c0f816078070360381701c0980e048216be1bb5b085ab86ed4c3768205a5f07d2f02296c0b4ae08a530ad290169340b47e0fa3e0451d8168dc1146615a3207caf83e578112b60e95a07cab83a558112a61595202ca683e4fc1f27c0893b07c9b8224cc2b2640386501c2f80e16c070ae0385301c1f80e0ec0706e0383301c178220b8070560382701c1180e0880703e0881e01c0e82e070070360381901c0b80e054070260381201c0880e0401f8b60fc5304dad826d4c1368605a5f0dd2f01696c0b4b405a570752b01694c0b4a405a4f07d2701690c0b48405a3f0ad1f0168f40b2be0595b02cab81654c0b29e0594e02ca183e5080b2720593302c9880e194070be0385b01c2b80e14c0709e0b84e01c2180e1080707e0383301c1780e0b4070560382a01c1480e0a00704e0582601c1282e090070460382101c0f816078070360381701c0980e0481569207b41055190225640f2a20594d044a48165140f2820386501c2680e128070920384803c2300e11417088038410541f00e0c81103c038120ee2d87714c3b68405a5f0452d81695c114a605a4f045218168f7062bc0e9560eca70564b8070ca0385f01c2d80e15c070a60384f05c2700e10c070840382f0441700e0ac0704e0382301c1100e0640702a0aa4e03d210165740b2aa0592d02c948164940b2420386501c2e80e1541509c0384201c1680e0a40704a0382102c0f00e0481f49e0fa4b07d2383e90c0b29e0594b02ca381650c0b2620592f02c9381648c070aa0384f01c2580e11c070860382f05c1700e0ac0704e0382301c1100e07c0b03c0381b01c0b80e04c070240fc5b07e2983ad6b026a40fb42c01a001657c0b2b60595702ca981653c0b2860593d02c9080e194070be0385b01c2b80e14c0709e0b84e01c2180e1080707a0b83c01c1880e0c00703e0581e01c0d80e05c0702603812 17 131071 7 127 11 2047 21 2097151
def cc_40_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0bd4b2e85412a3189d6bb339d802e98574c03981db926dc016e0034e45716cb5865a80ad4015f16af01530922adcce8e5d93221990c08771e3984101986040113e0011 0x6c5a03ada80eb6601ad6806b4d0268e409a310164f4089390164d40893103a1a80d8660360f80483d0120f0038390120d41d83200e0c4038300360781281201b5ac0ed6a01b59c06d6601b1ac06c6701b17c06c5e01b1740eb6b01ad6c06b5901ad4dbe35101ad2c06b430269ac05a5b01696406a5301694406a4b01a92406a4302690409a330225ac0596701657c0595d01655c0595501a54c0594f01a52c0694901651c069430225040593f0224cc0592f02248c0386b03a1a80486703a1980485f01a1780485d0121700385b00e164048570121540385301a1480385100e1400484f00e12c0484700e10c0483f07e0f8038333dc0c80482f00e08c0481f07e0780381b01205c0381314804807d6e01f1a407c5901f1540ab6902ad840ab590269a409a5902a8f809a320225a4089590165540a93e0224c80486d0561a80386900e1a0088660121940486400e18403859056160048550221500883e02a0c80881e02204807c5b01f15c07c5302ad6c0ab5301ed2c07b4302696c09a5301e92c07a4302a8f809a330268c80895b01655c0895301653c0794b01651c079430164fc0a93e0224cc089320164bc0892301217c0385b056168048570221580385301213c0384b01211c038430120fc0883e00e0cc0a8320120bc0382301207c0881e00e06c0481700e04c0881201f16c07c5702ad6c0ab5701ed3c07b4b01ed0c09a5b01e92c07a430268ec09a3302256c0595701653c0794b01651c079430164fc0893b0224cc0592f02248c0385b056168048570221580484f00e12c0484700e10c0483f0220f80383b0120dc0383302a0c80482f00e08c0481f0220780381b01205c0381302204807d6b01f59c0ac6b01f16c07c53026dac07b5b01ed4c0ab4e026d0c09b420229ac05a6701697c07a5b01695c07a5301693c0aa4e02290c08a420168fc08a3301e5b40796b01e5a8079676f0598079656ec5900795f01e5780795d01e53c0a94e01e535ba14c01e5140794301e5080793f0264f80793d01e4bc0892e01e4b40386b0561a8048670221980485f00e16c0485700e14c0484f0221380384302a1080483f00e0cc0482f0220b80382b01209c038230220880481f0120740381b01e0680381900e0600481701e058048150120500381300e04407b446e116007b5c03ad600eb5401ed4011b7c01ade006b746d8dc009a700165f0089706cd1a811c6601f17811c5d04715407c5201ed3408b4a022d1807b4501ed1009a390268c4089390224c41d86a0361980d81e04a04807b446cd16811b6501ed7806b5a01ad5807b526c8d3405a390168c40593d0164d40483d00e0e40483500e0c40b81e03e049b756b6d559db445a046dadb136a046d9c11b66046d7c07b5e046d6c06b5a046d5c06b56046d4c07b52022d3409a6b02696c09a5302690405a330168c40896b01659c0595f02256c0595702254c089410164bc0386b0761a8048670361980485f00e16c0485700e14c0483f0120f40383b00e0e4048370120d40383300e0c40482f00e08c0481f0360780381b01205c0381304a0480796c01a5900795c0225600e95401e540069446b91c009b700169f008a706b45f00697801a5d0089706ac5900795c01a55007d600235b806c6d01f1a406c6501f185ab4550269a409a590225a4089590121b4038690121940386101215408854022078088126bd5adac567026dac09b5b026d4c08a6b01699c05a5f02296c05a5702294c05a3f0225ac0896a02259daa16602257c0795e02256c0695a02255c0695602254c079520225340893f0264f80893d0224bc0892e0224b40386b0561a8048670221980485f00e16c0485700e14c0483f00e0cc0482f0220b80382b01209c038230220880481f0120740381b00e064048170120540381300e0463b56b8b159e2a46b89516e1b453026dac09b5b026d4e1734e026d0e113420229ac05a6701697c08a5b01695c08a5301693e0d24e02290e032420168fc05a3d0168d40896b8085a9fd167744599cb15f7245780895b720569bf1576f4558089536e45481194f6c0538089436a45080593f0164f80593d00e1ad7d06a01219d5a06601217c0385b01215c0385301213d4004e00e10cf60420120fc038330120bceb02e00e0ac0482700e08c5102201207c0481d00e06c0381901205c0481500e04c0381101ad6806b5601a8f806a3d0164b4089290164940892100e1940382d00e0a80382900e0a00982600e0940b82400e0840b81e00e0480ec5203ad340aa5f01a96c06a5702a94c06a3f02a8eda723902a8dc06a3303a8c40a95f01a56c0695702a54c0693f0164f40a93b0564e40a9370164d40693303a4c40f92f0764ac0f92707648c0386500e17c0385b00e15c0385300e0fc0383d00e0ec0383900e0dc0383500e0cc0383100e0bc0382b00e09c0382300e07c0b81e00e06c0381700e04c0381201ed3007b4001ed7807b5201e8f807a3d0164b4089290164940892100e1940382d00e0a40382500e0840b81e00e04809b4c01e8c00b84c00e1000ec5a03ad3407a5f03a96c0ea5701e94c07a3f6948eda423968c8dc07a336388c40795f03a56c0e95701e54c0793f0164f41d93b0564e40f9370164d4079330564c40f92f0764ac0f92707648c0386500e17c0385b00e15c0385300e0fc0383d00e0ec0383900e0dc0383500e0cc0383100e0bc0382b00e09c0382300e07c0b81e00e06c0381700e04c0381201f14807b520425040593d0224e4059350224c40386500e1040384000e0f40383900e0d40383102e078038126791780ab5b01ed4da134903a9699423201e57c0e95b03a55c079530565240594506e4fc1093300e1940385f00e16c0385700e14c0384900e1140383f02e0f80383300e0c80381f02e0780381b00e05c0381300e04806c5a01ad340aa5e02a94809a4101e8c40593d0224e4059350224c40386500e0f40383900e0d40383102e07803812 17 131071 7 127 11 2047 22 4194303
def cc_40_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe009df81da8ada80d903d012cf81c80fc800c683c601be10b51295bf9501928592809280900577326b97464b26402404240024002106208120801d071b040036 0x6d7c03eb87891c3c26f807b78f01ba01edc3be6c80d86403eb00235b80f8d207c61eea2a8225640b24a0485506c2a02e0781f02407d60ed9b07504c011adc07c6903e30f69154134da09a6504d2c82256411263d313002c968264a81324c059250242a8361501703c0c81203eb00235b80f8d207c61ec22a8169940b4aa05a3d02cb48265640b25c059220242a8361500b0540582603eb0758d83a846007c500462f01ed640f6a3d434504d2e826954134920895d044aa8225240b25a05925024228221101103c08812046b701f1a40f8c3d545502d3482696413463d3230044b6822594112b20593d04496822494090aa088540440f02204811addfc46f03636fe91ac0f8d3f846703632fcd18c0f8c3eb455f51b5ec4da7d26c7e8361f31acf8cd2fbc68605a6b02d348269641349609a43ee11f0268cfb24640895902ca782252c0b28e0894302c9ff5c4f811267d213202c978164b40b24a0486f0243680e1ac070d2048670243280e18c070c204855ad82a01213c070960484701c218120fc1707c038337c0190120bc070460481f05c0f00e06c0902e038132a80903a550136e005a7c0453801a5d39a2c9ce57c03eb801b1d39a8c808864e82bd73d5d811adc08d6d08e2c847144136d209b6102dac816d442169c09b42045348229840b4ba05a55065270229080b47a05a35044bd7305d8112d408969044b47005980f2c40896103cb0700558112aa0695408ca70225080b27c0593d0ac3d0221d8090ba038590242a80e1441109c11842044170220880903a038190240a80e0440fadc07c6903e2c82ada4156c209a6904d3082a8f8154640596d044b4816594112c20a93e054990121b4070d20486501c3082a0f8150640b81e2a00901f5ac0face07c6b03e3501f19f948cc07c5f03e2f01f174156d607b5b03da981ed2c1569207b4303da08269ac0f4b609a5903d2981e9440f49605a4902d218169041547c09a33055190225ac0b2ce0595f03cad8225640b2ae0795303ca881653c0b29a0794b02ca38165140b27e0a93e0449982a4c80b25e0892301c35df81a8090ce228660242f80e16c090ae038530242781213407096038490242381211407086038410241f82a0f8070660a8320241780e08c0903e2281e01c0d81205c0702653012036b581b59c1d8d606c5b03629826dac0d6b606b5304da18229ac0b4ce05a5f0352d81695c0d4a605a4f045218168fc114660696b034b501a59c1d2cc06957034ab01a5540d29e1194e034a181a5080d27e0993e0349e81a4bc1125c0692d01c3583a1a8090ce088660242f80e16c090ae038530242782213807086118420241f80e0cc0905e0882e01c1581209c07046088220240f81207407036038190240b8120540702603811e18ba01e570090b803850e3238016dc00b4f9c517c0243e00e1c00909807d78e1ab401b1f3848e0088640242e00e14011ad808c5c0243600e1838ecf5c4676046b70235b4238d211c6102db4816d84136b209b51085a7026d080b4da05a650452c8229441949c08a4202d1e8168d4112f5c1176e00b70225b40f2d9c015e034ad0225640d2b008952044a88225402329c0894202c9f0164f42b0f408876044370121b4090d80386902432856188070c203860044270461081105c088220240e80e0640902a03811 16 65535 7 127 11 2047 21 2097151
def cc_40_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb11a1ab8019fc17a15dc36d29b406c05a43680574b5d017405a0d6805a016805a00edf380cd0426389801250441100418a05041400110001 0x8e70026dc008a700225e0089700164f008e7e8055f5d05797115d5ff5717f959411c790471c411c69016de409b69042d3809b420229a40ca4e02290805a3d0168d4089690225a1cc15e022569c11560225481194e0225080593e0164f40593c0121f4038790121d40387101219408864022138118420220b808822012074038190120540381101f5f008d687ed1e006c747c9191640647dd151fb57c01f5c006c747351916306401b1b1f646058815007e7c70d5f006c6c7d5181f93700169c00597c0121f003870584151600547dd1b1f636057c1515d05401f5e1f55747c559006c7c023191f43480269200894857019003848012111db240758500fa04001f5b808d6901f58808d6101f581f245e01f165f145201f145e43697c0d85ef26e0269a5ee262026985dd23e7688c9ed16e0225a5ec162022585d813e7544c80592d0164940486d0121940b83e3e40c80b81e158049b2470046d900d8646c91e1e7468022da00d86478914807b5e01ad6806b5601ed49b234d0268e4089390120f4038390120d40383102e0780f81201f5a407d6179d189e545a022d89e435a03ed5809a390268c4089390224c40592d0164940b83e0120f40483c0120d40f83202e0780f81201f58008b6c01b5f007d706cd1e1e546802adf006b7802add006b70790da00d86401ad1006b600169800486c00e18007d60 14 16383 6 63 11 2047 22 4194303
def cc_40_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xde01ba0b4ca5eacbc057802e435326a487470a8c0d1419e1302ea00140007d0cc7cd881b0826082b9216e12dc05b80b01cf9a1273067a090c1200009 0x120f00383087916a1d36a780d9806b5a0168e405a310164f4059350761a80d8660360f80483d0120f0038390120d41d83200e0c403830036078128128815aa2347a8851da2045d026d2409b4101693408a4901691408a410168f405a350465e9de17601e5b80696a01a5980796201e5381194d01e5301194a0225240894887c5181194587051007942022504079400164f80593d0761e80d87601213403849012114038410360b812822012074038190120540381101e57007950046df005a7c0229c21917c0225c1dd1648695ae185670229ac05a6701697c08a5b01695c08a530168d40896b0425a8109677705981095f02a5780895b04255c0895302a5480f93500e1ac1b86a01219c0d86601217c0385b01215c038530120bc0d82e00e0ac0482700e08c1082201207c0381b01205c038138209000795c01e54008a4076c592072308184c215470850df009b700169f008a708149021317c0225c1da1648595ae12567026dac09b67026d7c09b5b026d5c09b530229ac05a6701697c08a5b01695c08a53022906042400168fc05a3d0228ec09a3a0168dc09a360168d40896b0265a8099677645980995f02a5780895b02655c089530265480994d0164fc0593d00e1ac1d86a01219c0d86601217c0385b01215c038530120fc0383b0120dc038330120bc0c82e00e0ac0482700e08c0c82201207c0381b01205c0381301e5700795004adf005b700269c20f17c0225c1d81648415ae0e567016dac05b67016d7c05b5b016d5c05b53016d3409a6b02696c09a530168f805a330168c80896b0325a80c96775c5980c95f02a5780895b03255c0895302a548059370164d80c9350164bc0592e0164b40386b0761a8048670361980485f00e16c0485700e14c0483f00e0ec0583a0120dc0583600e0cc0482f00e08c0481f00e06c0481700e04e0834001e57007950026d01d61648188c20b470026dc20534003e9f008a708285f0089707545900794c01e5020736c026d800fa6c0229820616c022581d415482116e05457026d6c09b57026d3c09b4b026d1c09b4302296c08a5702293c08a4b02291c08a430168fc05a3d0228dc05a3502256c0895a02255dd315602253c0a94e02252c0894702250c089420164fc0593d00e16c1585a01215c0885601213c0384b01211c038430120fc0383b0120dc038330120bc0882e00e0ac0482700e08c0882201207c0381b01205c038138315ae09567026dac09b5b026d4c09b41810d0008a6b02299c08a5f02296c08a5702294c05a4d0228fc08a3d0228d40896b0225a8089677485980895f02a5780895b02255c089530225480894d0164fc0593e0164f40386b0561a8048670221980485f00e16c0485700e14c0483f00e0cc0482f0220b80382b01209c038230220880481f00e06c0481700e04c11c5b04714c09b5b026d4c10b4e026d0c09b4201697c08a5b01695c08a5301693c0ca4e02290c08a420168fc05a3d0168d40896502257c0795e02256c0695a02255c0695602254c0795202253c1194e02250c089420224fc0993e0224f40892f0224b80892d01217c0385b01215c0385301213c0884e00e10c118420120fc038330120bc0882e00e0ac0482700e08c0882201207c0481d00e06c0381901205c0481500e04c0381101e5a1ce15c01a55008d7480116009b580229600796c7085900695800e16004854 15 32767 6 63 11 2047 22 4194303
def cc_40_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9edb38166a1c1318104fe11e463b06730ce601c0337c16c8cd709a81b50060a6bd1109ca08229604f0c9e011c8218814bc2410384070006200810004 0x9915ae5f56703f1ae5e45b95d14e5536a94cd6a51352934d0a433409049a80596b8fc5a8059670165980595f01656c0595701654c0594f01650c0593d0164840386b5fc1a8048675981980485f00e16c0485700e14c0484f504138038433fc1080483d0120f00383100e0c00481f0160780381b01205c03813016049b815c03a5300894802a5100894001e5700485c00e1423a6758e95d62b4798f516623451026d6409b51868d3a1634201697408a5901695408a5184093a0c2420168f405a3501e5b80696a01a5980796201e579d015d01e5700e95a0225640895803a55a3c15503a55007952022544079506dc539af1420164f80593d012174038590121540385102e138fe04202e0b859022012074038190120540381101e5700e95401ad0005a300120f003830854d4009b4082c94005a4c022901f01746b8541b614c02252239144022500fd0500279f23527c0429c00697801a5d1ef1540329f23327001a5e0069747b8590059340239f23527c0329c00697801a5d1ed1540164d010b7c8ccdc005a7c01a5e0069747b059008e7c01f5b005b700169f00697401f1a62f3696d8d8405a690169861923e84c8c80596d0165960f13e8284c80486d00e1a40486500e1840b83e3f00c80b81e160049c517c01e590038180120523a67e8e95a6274798e11c63737e026de636372026dc409b70860d3a123428d09f805a7d0169f008a790169d6322720229c408a7083893a092420168f405a358c45fa3017d8b85f00697a0225e40697801a5d9c417501a5d22d1720225c4089707f8595eb16401e5780695a01a558079526d4539ac1420164f80593d0121f4038790121d40387102e138fb04202e0b857022012074038190120540381101e5b00e9648ad9e62956a03f1ba2746a03f19a23462026d2409b4101693408a4901691408a410168f405a350465d5e617402a5b80e96a03a5980a96203e5381194d6c45300f94a0225240894803e5180f94503e5100f942022504089400164f80593d02e1380484d012130038490121140f84200e1040384002e0b80f82201207403819012054038117945d1b314c03e51009b4802292005a447905d00694c0225222814401a5000e97c0225e00a9740225c22957a88158a2747a8991da2045d026d2409b4101693408a4901691408a410168f405a350465e9e317601e5b80696a01a59807962046575b415c01a5381194d01a5300a94a0225240894802a5181194502a51006942022504069400164f80593d0761e80d87601213403849012114038410360b81282201207403819012054038110120f00383001e5300894889051007940026dc005a7c0229c22217c0225e1e01740225c1df16401e5321e144878d7008b4c01213003840 15 32767 6 63 11 2047 22 4194303
def cc_40_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc262c0c6c042c040c040bb93ba84b165ad8fa1329c538d7c89507b39741c73c16c5e5d3d5796578052554ade4ac04a8142a038692ee624a9196d0e6c071d001c 0xfd7a9755880fc7a03f1da5d45d03ede806b6a01ed8a5035002ad280ab4801ad0806b4003e9e80f97a0165d80594d016524059450165040593d0164840f87a0361d80484d00e1240484500e1040483d0120f00383100e0c00581e0160480ab5801ad425b34801ed000483c00e0c25b45c01a9425b45a03eda80fa6a03e99a5a24103e5a8059660164b4059290164940592103e1a80d8660120b403829012094038210160780581293cd4007b40016510038309755a80fc7a03f1da5d45d03ede806b6a01ed8a4e350970d2a5934801ed0807b4003e9e80f97a0165d80594d9605280594904252005946016514059440165040593d0164840f87a0361d80484d00e1240484500e1040483d0120f00383100e0c00581e0160480fa6d01a9a806a6603e99406a5a03e9380fa420165740595502e1380f84202e0b80f822016078058129595a40fc5b03f14c0fa5f01e9780fa5b01a9680fa5701a9580fa5301e9480fa4f03e9380fa4303e9080596501657c0595b01655c0595301653c059430164bc0592d01217c0385b01215c0385301213c0b84e00e10c0f8420120bc0b82e0120b40482c00e0ac0382901209c0482500e08c0f82200e0840382001207c0581e00e06c0481700e04c0581201b1680eb6a03ad9806b4d03a9a80e96a0165980593d0164e4059350164c40e86a0361980483d00e0e40483500e0c40581e01604806d6b01b59c0ec6b01b16c06c5303ada806a6b01a9a806a6703a99806a4f95093806a4301a9080596b03a5a8059670165980595f0165740595b01655c0595501654c0594f01650c0592f0164b40592b0164a405927016494059230164840386b03a1a80486703a1980485f00e16c0485700e14c0484f07e138038434041080482f0120b40382b00e0a4048270120940382300e0840481f0160780381b01205c0381301604807d6e01f1640ab6902ad840596d0165a4059650165840486d00e1a40486500e1840a83e02a0c80581e01604807d6b01f59c0ac6b01f16c07c5301e9ac07a6a01e99e5226601e93c0aa4e01e90c07a420165ac0596701657c0595d01656c059570165540595301653c059430164bc0592d0164ac0592901649c0592501648c0592100e1ad8106a01219c2286601217c0385b01215c0385301213c0a84e00e10c0a8420120bc0482d00e0ac0382901209c0482500e08c0382101207c0581e00e06c0481700e04c0581203f1a80fc6603eda80fa6a03e99807a5e03e9740fa5501e94807a4a03e9240f96a0165980594d016524059450165040593103e1a80d86601213403849012114038410360b80f822016078058120165100fc6a03f1980fb6a03e97406a5a01a9580fa5501a9280fa4903e5a8059660165364f14a0165241094801651805945016510059410164c40f86a0361980484d00e1240484500e1040d82e03e0880581e0160480fd6b03f59c0fc6a94116a4e45203eda80fa6b03e9a80fa6703e9980fa5f01e9780fa5b01a9680fa5701a9580fa5301e9480596b03e5a8059670165980595f01656c0595701654c0594d016504059310164bc0592d00e1ac0f86a01219c0d86601217c0385b01215c038530121354504c00e105000400120bc0d82e0120b40482c00e0ac0382901209c0482500e08c0f82200e0840382001207c0581e00e06c0481700e04c0581292d5964b46503e9a40fa5d03e9540fa4d03e9240fa4503e9040594d0165240594501650405931012134038490121140384102e0b80f8220160780581292d5ba4b45903e9b40fa6903e9940fa6103e9340fa450165b405969016594059610164c40486d00e1a40486500e1840b82e03e0880581e0160480fc6a03eda80fb6603ed780fb5d03ed564835203e9a80fa6603e9580fa5503e8fa4823d03e5a8059660165040592d0164a4059250164840f86a03e1980f83e03e0c80482d00e0a40482500e0840581e0160480592403f1a80fb5d920d680fb5603ed540fa6a03e9980fa5e03e9740fa3e9208f40f96a016598059410164b64712a0164a410928016498059250164900592103e1a80f86603e0f80f8320120b403829012094038210160780581202f16c0bc5702ed680ba5b02e95c0fa4f03e92c0fa4703e90c0495b0125680495702e5580494f01252c0494701250c0392f00e4b80392d01616c0b85a01615c0585601613c0584b01611c058430160c40582f01609c0582301207c0481b0120680581950c06004817012058048130120440fc5b03f15c0fb5a03e96c0fa5703e93c0fa4b03e91c0fa4301656c0f95a01655c0595601653c0594b01651c059430164c40592f01649c0592300e16c0385a00e15c0f85600e13c0384b00e11c0384300e0bc0482e00e0b40381f0160780381b00e05c0381300e04a4c45b92915e4235a03e96c0fa5703e93e4924b03e91e4624301656e4015a01655c0595601653c0594b01651c059430164c40592f01649c0592300e16d8005a01215d6705601213c0384b01211c038430120be4502e00e0ac0482700e08e4402201207c0581e00e06c0481700e04c05812032d3c09b4b032d1c09b4303e93c0fa4b03e91c0fa430328ec0ca370268cc0594f01652c0594701650c0593f0164f80593b0164e4059330264c8059310164bc0592701648c0484f00e12c0484700e10c0483f00e0ec0483700e0cc0482f02e0b80382b01209c0382303e0880481f0160780381b01205c038130160480fc5b03f14c0eb5a03ed0a4234003297c09a5b03295c09a5303293c09a430328f40595f01656c0595701654c0594f01650c0593d0164bc0592e0164ac0592901648c099220164840485f00e16c0485700e14c0484f02e1380384303e1080482f00e0ac0482700e08c0481f0160780381b01205c038130160480fa4f03e92c0fa4703e90c0595503e53c0894b03e51c089430224c40f92f03e49c0892301213c0384b01211c038430120bc0b82e00e0ac0482700e08c0f82201207c0b81e00e06c0481700e04c0f81203f16c0fc5303ad680fb42900d000596503e57c0895b03e55c0895303e53c0894303e4f40892101217c0385b01215c0385301213c0b84e00e10c0f84201207c0b81e00e06c0481700e04c0f812 16 65535 6 63 11 2047 22 4194303
def cc_40_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x978096848bac84db8481848083c37d1b7c047a866eef6e4268d6597e54d2463b45044500438637ef36c434c834812e981fbc152a0d200bc50b810b800790001e 0x9fd1c27e37c026dc00c97ca015ae7d567026dac0cb67032d7c09b5b032d5c09b530229ac12a6a01699c0ca6601697c08a5b01695c08a5302290405a3f0168f405a370168d408a330325980a95e0324d80992e00e1ac1d86a01219c0d86601217c0385b01215c038530120fc0383b0120dc038330120bc0c82e00e0ac0482700e08c0c82204b16c12c5304ad080ea5604a9380596502257c0895b02255c0895302253c089430224f40485f00e16c0485700e14c0484f0221380384304a1080481f0220780381b01205c038130220480693c9e4df005b740324d005d6e0171bc05c6b01719c05c63016dac05b639e8d2e783430328c80596e0325180c93e0121bc0586e00e1ac0486700e18c0586201213c0384b01211c038430120fc0b83e00e0cd0503202adf006b7802add006b70062df007b78032dd007b700224e0059340331bc06c6d0331ac07c6903319c06c6503318c07c61032dac0cb69032d8c18b619d8d2e753430328c80896b0225a40895901653c0894b01651c089430164fc089330164b40486f0121b40386b00e1a4048670121940386300e1840484f00e12c0484700e10c0483f02e0f8038334100c80481f02e0780381b01205c038130320480486406615007d6e01f1640ab6902ad840aa320165b408969016594089610165540486d9cc1a80386900e1a00b8660121940486400e1840a83e02a0c80b81e03204807d6b01f59c07c6b01f1a807c679c91980ab6b01ed6c07b5301ed2c0ab4901ed0c07b4102a8c80896b01659c0595f01e56c0895901655c0795301e5440594f0165340794b022524059470165140794301e5040593f0224cc0386b60c1a8048670661980485f00e16c0485700e14c0484f0121340384b01e1280384900e1200484701e118048450121100384300e1040483f02a0f80383302a0c80481f0320780381b01205c0381303204806c5a03ada80eb6601ad340e96a0325980593d0224e4059350224c40e86a0361980483d00e0e40483500e0c40c81e03204806d6b03b5a806d6701b59806c6b01b19c0eb6b01ad6c06b5901ad4e7035101ad2c06b430225ac0e96a01659c0c96601657c0595d01a56c0695901655c0595501a54c0895101653c0694b01a5240594701a50c089410164fc0893300e1ac0e86a01219c0e86601217c0485d00e16c0385901215c0485500e14c0385101213c0384b01211c038430120fc1983e00e0cd0303201207c0c81e00e06c0481700e04c0c81201ed700cb5803ad5007b509b51c012b7c01ade006b74032dc00ca709b95ae6c567032dac0cb6a032d9c12b66032d7c07b5e032d6c06b5a032d5c06b56032d4c07b520225ac1296a01659c0c96601657c0895b01655c08953022504089330224c40386b0761a8048670361980485f00e16c0485700e14c0483f0120f40383b00e0e4048370120d40383300e0c40481f0320780381b01205c038130320480795c0225600e95401e54009b700169f008a707145f00697801a5d0089709a059007d600235b806c6d01f1a406c6501f1866845503eda40fb6103ed6409a320165640593e0224c80592d0121b40386901219403861012154088540220f80f832016078058129a95ae6956703f1ac11c5b04714c09b420169ac05a6701697c05a5b01695c05a5301693c05a4e01690c08a420168f40896b0225a80896799c5980895f01e5780895b01a5680895701a5580895301e5480894f046538089430225080593d00e1ac1586a01219c0886601217c0385b01215c0385301213c0884e00e10c118420120bc0582e00e0ac0482700e08c0582201207c0481d00e06c0381901205c0481500e04c03811a495ae8d567a2d1ae8745ba0514e7c3420229ae7b26a01699e7726601697c08a5b01695c08a5301693c08a430168f6741669c457a6f1569ac53a6612e00e1ad8206a01219d6906601217c0385b01215c0385301213d4604e00e10d020420120bcec02e00e0ac0482700e08c5a02200e0640481598d9d66357503f1e40fc5903f1465637801ada807b6203ad680eb5801ed4807b5003ed0a4c34001657405959016554059510164f405921012174038590121540385102e1380f8420120f40483c00e0c4038300160780581201ade26137092cd000483c00e0c26167c9855a40fa4e03e908059310164b4059290164940592102e1380f8420120b403829012094038210160780581298d9fa6356903f1e40fc7101ade806b78988dca6037001ad6807b5203ed0a4a3400165f4059790165d4059710164f4059210121f4038790121d40387102e1380f8420120f40483c00e0c40383001607805812 16 65535 6 63 11 2047 22 4194303
def cc_40_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb519530f26e5519bb878abab25bf2cbb494e5ea04dcb7965a82260e930009010478123410de786f00289e144009c0c4c04171e0a8204a142500118208c00048401020001 0xa815a80fc7a03f1daa045d03ede80fb76026d2409b410169e80fa7601e9b805a6a01a99805a6201e93805a4d01e93005a4a01692405a48a7c91805a4504291005a4201690405a400468f805a3d01653405949016514059410164e40593103e1e80d87601213403849012114038410120b40582a00e0a40382801609804825012090038210160780581203f16c0fc53016d9405b5f016d6c05b5a016d5c0eb56016d4c05b4f03ed3805b43016d0809a5f02696c09a5702694c09a4f02690c05a3b0168e80595f01656c0595701654c0594f0165380594303e5080592b0264a80592901649c0592601648c0592101217c0385b01215c0385301213c0b84e00e10c0f8420120fc0383b0160e8048370160d8038330120bc0382b01209c0382301207c0581e00e06c0481700e04c0581203ed2c0fb430169b405a4f01692c05a4a01691c0ea4601690c05a3f03e8f805a330168c80596101653c0594b01651c059430164fc0593e0164cc0f93201213c0384b01211c038430120fc0b83e00e0cc0f8320120bc0382b0160a8048270160980382301207c0581e00e06c0481700e04c058120175b80fc6f01b1b40fc6b01f1a40fc6701b1940fc6301f1840fb6b03eda40fb6303ed840fb4b03ed0c09a6b0229a409a5902692c09a430268cc0595501653c0594b01651c059430164fc0593e0164cc0f93201648c0486f0121b40386b03e1a80386900e1a00486702e198048650121900386300e1840484f00e12c0484700e10c0483f02e0f80383303e0c80482f00e08c0481f0160780381b01205c0381301604807d6e0171a407c5902ada40ab610269a409a610165b405969016594059610164f80a9320121b4038690121940386102a0f80a8320160780581201f5ac07d6701f1ac07c6a01f19e9a46601717c05c5e0171740ab6b01ed6c07b5301ed2c0ab4901ed0c07b410269ac07a5b02696407a5301e94407a4b02692407a4301e90409a330165ac0596701657c0595d01656c059570165540595301652c0594901651c059430165040593f0164f80593302a4c80592f01648c0386b06e1a8048670421980485f00e16c0485700e14c0484f0121340384b00e124048470121140384300e1040483f02a0f80383302a0c80482f00e08c0481f0160780381b01205c0381301604806c5a03ada80eb66016d6806b4d03a9a80ea660268e409a310165040593d0164e4059350164c40e86a0361980483d00e0e40483500e0c40581e01604806d6b03b5a806d6701b59806c6b01b19c05c5f01717805c5d03adac06b5b01ad6406b53a60d4406b4b01ad0c09a6b03a9a80ea6601a96c06a5901a94c09a5101a92c06a4901a90c09a410268cc0596b01659c0595f01656c0595901654c0595101653c0594d01652c05947016514059430164fc059330164bc0592300e1ac0e86a01219c0e86601217c0485d00e16c0385901215c0485500e14c0385101213c0384b01211c038430120fc1083e00e0cc1b8320120bc0382301207c0581e00e06c0481700e04c0581203f5ac0fd6703edac0fb6a03ed9c0fb6603ed7c07b5e03ed6c06b5a03ed5c06b5603ed4c07b52016d3409a6b03e9a80fa6602696c09a5302690409a330228c40596b01659c0595f01656c0595701654c0594d0164a4059230164840386b03e1a8048670361980485f00e16c0485700e14c0483f0360f80483d0120f00383b00e0e4048370120d40383303e0c80383100e0c00482f00e08c0481f0160780381b01205c038130160480fd6b03f59c09b6b03eda80fb66026d6c09b53026d0405a6b0169a805a6703e99805a5f02a97805a5b01695c05a5301694805a410168fc08a3e0168f40896b03e59c0f95f02256c0f95702254c0594d0224cc059270164980f92500e1ac0f86a01219c0d86601217c0385b01215c038530120fc038330120bc0382b0160a8048270160980382301207c0d81e00e06c0481700e04c0f812a995aea256703f1aea145ba7914c09b6ba74daa9c366026d6c09b53026d0c05a6b0169a805a67a6c99805a5fa6497805a5b01696805a57a5c95805a5301694805a4fa5893805a4301690805a3f9988f805a3d0165ac0596701657c0595b01655c0595301653c0594e01650e951420164e4059330164c40386b6101a8048675a81980485f00e16c0485700e14c0484f520138038434241080483f00e0cc0482f0120b40382b0160a80382900e0a004827016098048250120900382300e0840481f0160780381b01205c038130160480c94c02a51291675a455d68c479a4d16686451a00d0805a5d02296405a5502294405a3d01e5b80696601e5780795c03a5580c9549b853a6a12e012174038590121540385102e1390804202e0b85c02200e064048159fcd4009b4002292005a449b45700c94c0325110705001a5d0038680121929167ea455a689479a411c68f372032dc27d3420169f408a790169d408a710168f68e17e0325f00697601a5d00795e01a55a6c14e9a44b80487d00e1e40487500e1c40b84e4181080b82e16c088038190120568c679a295a80fc6ea251a80fc66a1918805a4d02292405a4502290405a3d02a5b80e96603e5380c94c03e5180c94403e4b80b84e0121340484c00e1240484503e1080384100e1000b82e03e0880381901205409b4801a5300c9440325f00a974a295ea84562a251ea88476a1117412a7a9e89d805a4d02292405a4502290405a3d9d85d80796e01a5980694e01a5300a94602a5101192e0761e80d87601213403849012114038410360b81282200e0640481502292005a4401e5300c944026dc008a780169d00c97c0325d008b4c01e4f28456aa191ea85476a1117412a7a9e09d805a4d04a92808a490229228324601691405a4402290405a3d9d45d80796e01a5980794e01e532821460325101192e0761e80d87601213403849012114038410360b81282200e0640481501e57008a48 17 131071 7 127 11 2047 22 4194303
def cc_40_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b2122c018a021ffd1798cdcc346b6f5a59061cf56ab95aa01658a59209640157831433648909024037b1cd6902e2f09b3b1e314534b0e6cc38820e004360406cd801b3002080001 0x9c5001697008a50820902072300271c2bd37c026dc005a7c0229c20524003e5f008970af95aebc5670271ac0cc6a04319810c5e02716c09c5303314809b6b032d9c0cb5f026d6c0cb57026d4c08a6b0429a805a6703299805a5f03297808a5b01695c08a5304294805a4f02693808a4902290c09a42022906042400168fc05a3d0228ec0ca3a0168dc0ca360168d408a330225ac0f96703e57c0895b03e55c0895302653c0c94d03e514089430164fc0593d0324dc059350224cc0386b06e1a8048670361980485f00e16c0485700e14c0484f00e10c0483f00e0ec0483700e0cc0482f0320b80382b01209c038230320880481f0360780381b01205c0381304204810b5f042d6c10b57042d4c10b4101699408a5f02a97808a5b02295c08a5302294808a4d0228fc0fa3e0228ec08a370228cc08a320225940895f02256c0895a02255c0e95602254c0594d0224fc0893b0224dc0893301217c0385b01215c038530120fc0383b0120dc038330120bc0882e00e0ac0482700e08c0882201207c0881e00e06c0481700e04c088120175b805c6f0171ac05c6901719c05c6302b18405a6f0169ac05a6901699c05a6304698410a4f03292c10a4703290c0ca310165bc0596e03e5b40f94f02252c0e94a03e51c0e94602250c0593d0324bc0892b03e49c089230121bc0586e00e1ac0486700e18c0586201213c0384b01211c038430120bc0382b01209c0382301207c0b81e00e06c0481700e04c0f81201f5ac0ad670171ac05c6a01719c0fc6601717c08c5e0171740ca6b03e99c07a5f02a96c0aa5701e94c05a4f01692c11a4901691c05a430169040ca310225ac0f96702256c0695a02a55c0695601e54c059470165180f9450164f40c92f0224ac0f92702248c0386b03e1a8048670361980485f00e16c0485700e14c0484f00e12c0584a01211c0584600e10c0482f00e0ac0482700e08c0481f0360780381b01205c0381303e04807d6e0171a407c590269a409a6104295410a310225b4089650225340694a01a518089450164f40881e02204807d6b02b59c10b6b042d9c07b5f02ad6c0ab5701ed4c10b4101e9ac08a6a02299eb726601697c05a5e01697408a4d0228fc10a3e01e8ec08a3701e8cc08a320225ac0896701e57c0895d02256c0695a02255c069560225540594d0224fc0893b0224dc089330224ac0692a00e1ac1586a01219c0886601217c0385b01215c038530120fc0383b0120dc038330120bc0382b01209c0382301207c0881e00e06c0481700e04c08812042d7c10b5b042d5c10b5301697c08a5b01695c08a530168fc08a3b0168dc08a330225940895f01e5780895b01a5680895701a5580895301e5480894d0224fc0993e0224ec089370224cc089320224bc0892e0224b40485f00e16c0485700e14c0483f00e0ec0483700e0cc0482f0220b80382b01209c038230220880481f0220780481d0120700381b00e06404817012054038130220480381100e04006d7c01f5c2b427c01a9e00fa7401a9c0089280164900487c00e1c00485c00e14007d6001b5f007d70026dc2b227c01e9e00fa7401e9c2b12640121f00387000e0a0048240235b80fc6f01b1b40fc6b01f1a40fc6701b1940fc6301f1840fa6f03e9ac09a6903e99c0fa6302698410a4facc92c10a47ac090c0895901653c0894b01651c089430164bc0892b01649c089230121bc0b86e0121b40486c00e1ac0386901219c0486500e18c0f86200e1840386001213c0384b01211c038430120bc0382b01209c0382301207c0b81e00e06c0481700e04c0f81201f5ac07d6a01f59c0fd6601f1ac07c6a01f19c0fc6601f17c07c5e01f1740fa6b03e99c07a5f01e96c07a5701e94c07a4f01e92c09a4901e91c07a4301e9040896b01659c0795b0225640595701e54c0795101651c059450164bc0892b01649c0892300e1ac0f86a01219c0d86601217c0385b01215c0385301213c0484d00e12c0784a00e1240384801211c078460121140484400e10c038410120bc0382b01209c0382301207c0d81e00e06c0481700e04c0f81201b5ac06d6703adac0eb6701ad7c06b5b01ad5c06b530229ac08a6a01699c0ea6601697c06a5e01695c06a5301a94805a3f0228ec05a370228cc0696b01a5a80696703a5980695701a5580695501a5340693f0264f80693b01a4dc0693301a4c80692f0224b80692d00e1ac0e86a01219c0886601217c0385b01215c038530120fc0383b0120dc038330120bc0882e00e0ac0482700e08c0882201207c0481d00e06c0381901205c0481500e04c0381101b5ac0ed6a01b59c06d6601b1ac0ec6a01b19c06c6601b17c06c5e01b1740ea6b03a99c06a5f01a96c06a5901a95c06a5302694406a4f01a92c06a4701a90c0896b03a5a80596703a5980595f01a5780595d01653c0694e01a52c0694901a50c069420225040592f0224ac0592702248c0386b03a1a8048670361980485f01a1780485d0121700385b00e164048570121540385301a1480385100e1400484f00e12c0484700e10c0482f00e0ac0482700e08c0481f0360780381b01205c0381303e04807d6e01f1a407c590269a409a61042954089690225640486d00e1a40486500e184048550221500881e02204807d6b01f59c10b6b042d9c07b5f01ed6c07b5701ed4c08a6b01699c05a5f01e96c05a570168fc08a3b0168dc08a3301e5ac0796a01e59eab16601e57c0795e01e5740794d01e4fc0993e01e4ec0793701e4cc0793201e4bc0892e01e4b40386b0561a8048670221980485f00e16c0485700e14c0483f00e0ec0483700e0cc0482f0220b80382b01209c038230220880481f0120740381b00e064048170120540381300e0440fd6b03f59c09b6b026da80fb66026d6c09b530269ac09a6a02699c0fa6602697c07a5e02696c06a5a02695c06a5602694c07a520228fc08a3e0228f40896b01659c0595f02256c0595702254c089390224cc0893100e1ac0f86a01219c0d86601217c0385b01215c038530120fc038330120bc0482d00e0ac0982a00e0a40382801209c098260120940482400e08c0382101207c0c81e00e06c0481700e04c0c81203f5ac0fd6703edac0fb67042d7c10b5b042d5c10b53042d0408a6b0229a805a6703e99805a5f03e97808a5b01695c08a5302294805a4d0168fc0fa3e0228ec05a370228cc08a320225ac0896a02259c0f96602257c0f95e02256c0895a02255c0f95602254c089520165340893f03e4f80893b0224e80893703e4d8089330224c80386b00e1a80386703e1980385f00e16c0385700e14c0384d00c1300383f00e0ec0383700e0cc0382f0220b80382d0360b00381f0120780381d012072cd56bb1959ec436b042d9c10b5fb08d6c10b57afcd4ebb3410229aeba26a01699eb926601697eb825e02296c05a5702294eb625201693405a3fa548f808a3b0168dc08a3380c8c80896bad45a80f967abc5980f95fab85780895bab45680f957ab055808953aa85480594d03e4fea913e0224ec0f9370224cda913200e1ad8506a01219c0d86601217c0385b01215c038530120fc0383b0120dc038330120bc0d82e00e0ac0482700e08c5d02201207c0d81e0120740481c00e06c0381901205c0481500e04ea801200e04403810a959d6a557503f1e40fc5903f14409b59026d4407a6e0169a806a6601698807a5e01697407a5c01696805a590169600ea560169540ea5401694805a510169400fa4e01690a6a23e0168f40595d016564059550165440594e03e508059390164c40485d00e1640485500e1440b84e03e1080482d0160a80382900e0a0058260120940482400e0840581e0160480382801209005e7c0169e006a740165f003828a959faa556903f1e40fc71026de409b71a909f805a7d0429f005a7a0169e405a7801a9d805a7501a9d005a720169c405a7001e97805a5a01a95805a5203e93805a429a48f805a3d0165f80597d0165f0059790165d6a31720165c4109700165380f9420164e4059310121f4038790121d40387102e1380f8420120b40582a00e0a40382801609804825012090038210160780581203f5eaa056203f1e80fc76a811740fb7a03edd809b49026d0405a7a03e9d807a6e0169a806a6601698806a4e01693406a4c01692805a490169200aa460169140aa4401690805a4101690011a3e0168f40594d01652405945016504059390164c40f87a0361d80484d00e1240484500e1040482d0160a80382900e0a0058260120940482400e0840581e0160480382801209005b4c 18 262143 7 127 11 2047 22 4194303
def cc_40_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf91dec22f00d65a5afc657e02b80f4828a30251802850f3a118f9b416cdfe1ae23a5ea5286dd3b109d80478ea3809160c8a0236dc9a22895784688141e89c08401c0040 0x2e257d02b5c405b7d04adf005b71016dc2df35e016d680eb56016d4805b4d03296805a320168c00597d0165f00597104a5c00595e042548059410164b40592c0121f4038710120f40583a00e0e4038380160d8048350120d0038310160780581204adf005b7804add005b700225e00597400e0e00483403f1f012c7404a5200594400e1e004874b755d80ad6e016deadc37601edb805b6a01ad9805b62016d6405b58016d5412b54016d340aa6a0425e8059760165b80796201656412958016554059540165041b87a0361d8038590121540483d0160e80383900e0e0058360120d40483400e0c40581e01604ad937404ad7005b5803ad5005b500425e00595c0225400485c00e140038380120d012d7803f5c2d956800e1e00487401217003850b699e80cd6d016dead8376016db412b6c016d8405b6001ed7805b5a01ad5805b52016d340ca7a02a9481097a0165d80596d0165b00596104a5800595e02a5480594106e1e80d8760121b40486c00e184038600120f40583a00e0e4038380160d8048350120d0038310160780581201e97009a5803a95007a50026dc2d527c01a9e006a740269c00597c0425c009d6e01b1b407c6901b19407c610169a409a590165b4059650164b4059250121b4038690121940386101607805812b595aed4567026dac09b5b026d4c09a6b0269a809a67b4c99809a5f01e97809a5b01a96809a5701a95809a5301e94805a3f0168f805a3d0165ac0596701657c0595b01655c059530165040593f0164f40593500e1ac1d86a01219c0d86601217c0385b01215c038530120fc038330120bc0482d00e0ac0382901209c0482500e08c0382101207c0581e00e06c0481700e04c05812016d7c05b5b016d6805b5703ad5805b53016d3410a5f03296c10a5703294c05a3f0168ec05a370168cc0596503e57c0a95e02256c0f95702254c0a9520164dc0593603e4d40c92f0324b80892b03e49c089230324880485f00e16c0485700e14c0483f00e0ec0583a0120dc0583600e0cc0482f00e0ac0482700e08c0481f02e0780381b01205c0381303e04807d6e0171a407c5901699405a5501692806a460168f409969026584109550160a80582601f5ac0ad67016dac05b67016d6c05b5a016d5c06b56016d4c05b4d0329ac10a6701e97c0aa5b02a95c07a530168fc05a3b0168dc05a3301e5ac0a96a02a59ed016601657c0595e016574059370164d80a93502a4bc0c92e01e4ac0a92701e48c0a92200e1ac1d86a01219c0d86601217c0385b01215c038530120fc0383b0160e8048370160d8038330120bc0382b01209c0382301207c0381b01205c03813ba95aee7567016dac05b6a016d9ee6366016d7ee435e016d6c05b5a016d5ee3356016d4c05b52016d340ca6bb7899edb25f03296ed725703294c05a3f0168eed22390168dc05a330168c40596bb445a8059670165980595f0165780595b01655c05953b3c548059410164bc0592e0164ac0592701648e0d12200e1ad8606a01219c0d86601217c0385b01215c038530120fc0483d00e0ec0583a00e0e4038380120dc058360120d40483400e0cc038310120bc0382b01209c0382301207c0581e00e06c0481700e04c0581202b9d40ad75032d640ab51af8d0407a6e01e98807a5e01697405a5c02296405a5501e94808a5102294005a4d03e8fa0c23201e5b80a96d01e5b00696a01a5980f96503a5900796201e5780a95d01e5700a95a0225640895802a5580f95503a55007952022544079500165340f93e6bc4c80485d00e1640485500e1440b82e03e0880b81e0120740481c00e0640481503e0480381100e0400ae7c03e9f2c927001a5e00697401a5500594400e0400ad69026d2409b4102a9780aa52016936cb24a03e91805a4503e8fa0b23203e5740695a01a5580f9550165340694a01a518059450165100f93e6b84c80b82e03e0880b81e00e0640f81200e0440381001651003810b251c005a7c01a5e00697401a5500381003e5f00795c02b9f80ad69b311caca470032de40cb71af0d040fa7e0169f405a7c0229e405a75b209c808a710229c00aa5e02a94805a4d03e8fa0923203e5f80f97d03e5f00697a0225e40697801a5d80f97501a5d2c71720225c40897001e5780f95d03e5700695a01a5580f95501a550079520165340f93e6b04c80487d00e1e40487500e1c40b82e03e0880b81e0120740481c00e0640481503e0480381100e04005a6c0229800f96c01a5a0069640225800486c00e1800481c00e0400cc6a04319809c510331400ab6e032daac536602ad880ca6e04298805a5d02693805a4d03e93005a4502690809a3e0168f405a3c0228e405a350268c808a310228c00f96e03a5a80e9660425880595d0265380c94d0265300f9450265080993e0324f40993c0324e8089390224e00c93603e4d40f9340264c8089310224c00483d00e0e40483500e0c40b82e0320880b81e0120740481c00e0640481503e0480381100e04008a780169d00e97c0225e00f9740225c00481c00e0400cc7a0431d80ac6e02b18809c51032deac337602ad380ab4d0429e80ca7602a9b80aa6201697409a4e02690805a3d0328e808a390228e00ca360168d405a340228c41097aacc5d80796e01a5a80696601e5880595d0265380994201a4f80c93d01a4f00c93a0224e4089380324d80f93503e4d0069320224c40693006e1e80d8760120f4038390120d4038310320b80c8220360780481d012070038190120541081200e0440381001651003810b051c00cb400169f008a700329900f97c0225e00f9740225c2b116400e1e0048740120700381002b1a80ac660271440cc5002adeac0376032d380ab4d0429e80ca7601e9b807a6201697409a4e02690807a3e0168f405a3c0228e405a3501e8c808a310228c01097aac05d80796e01a5a80696601e5880595d0265380994201e4f80a93d01e4f00a93a0224e40893802a4d80f93503e4d0079320224c40793006e1e80d8760120f40a83a00e0e40383802a0d8048350120d0038310320b80c8220360780481d012070038190120541081200e04403810 17 131071 7 127 11 2047 22 4194303
def cc_40_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc46e5c0f270f9380c9c06461322038c89b620d943aca015b93ad80d5c226e81350487a639d418d829ed042d92140506086a32279b11e3c5378094101c580e0007000007 0x1f5a407b5ebd0d36fb2410268e409a310224e40483d00e0e40483500e0c40b81e03e04810b7c026dc010a64026de010b74042d9007a640224a00382801209005c6001a5800486c00e18007d60bed1c009b70042d92fa27c0269e2f92740269c2f826404250007d6e0171ac05c6901f1670036bbccda6ff363bf8d840ab4b01ed0c10a6fbf49ac09a6904299efc26302698410a5501e93c0ea4b03a91c07a430428fef72330225ac069690225640594f02252c0e94a01651c0e9460164fed013e0224ceb71320164bc0892b01649c089230121bc0486d00e1ac0386901219c0486500e18c0386101213c0384b01211c038430120fc0b83e00e0cd0c0320120bc0382b01209c0382301207c0b81e00e06c0481700e04c5f01201f5a40ac6501ed7807b5201ed28089390224c40b83e00e0e40f83200e0c40383002e0780f81201f5a40ab65016d7806b5a01ad5805b52bd0d3409a390268c40593d01a4e40593501a4c40483d00e0e40483500e0c40b81e03e04807b44042d7009b40bc897018a4c0269200aa440269001b85001f5ac0ad67bd51a807c5202adaef336a02ad9c0ab66016d4c05b5201ed36f126b04299c07a5f02a96c0aa5701e94c10a4d02a8fc0aa3b0268e40aa3702a8cc09a310225ac0596701657c0895b01655c089410224cc069310164bc0892b01649c0892300e1ac1d86a01219c0d86601217c0385b01215c0385300e1050b0400120fc0483d00e0ec038390120dc0483500e0cc038310120bc0382b01209c0382301207c0d81e00e06c0481700e04c12812026dc00fa7c01a9e009a7001f5aeef5670471ac0ac5b01f14c09b6b026da810b6601ed7809b5b01ed4c07b52026d0c09a6b0269a809a6704299807a5f01697809a5b01694c05a5202693c10a4e02690c09a4201e8fc07a3e01e8f40896b01659c0595f02256c0595701e54c0594f032538089430425080593f0224e4089330224c40592f0224ac0892902248c0692100e1ac1b86a01219c1086601217c0385b01215c0385301213c1084e00e10c118420120fc038330120bc0482d00e0ac0382901209c0482500e08c0382101207c0c81e00e06c0481700e04c0c81201b5ac06d6703b1ac06c5b01b14c0cb6b03ad9c06b5f01ad6c06b5701ad4c10b4f032d0c05a6b0229a805a6701699805a5f01697805a5d01695c05a5501694c06a5201693c05a430168fc05a3b0168dc05a3301a5ac0696a01a59c0e96601655c059560165540694f04a5380694301a5080693f0264f80693b01a4dc0693301a4c80592f0164b80692d00e1ac0e86a01219c0886601217c0385b01215c0385301213c0884e00e10c128420120fc0383b0120dc038330120bc0582e00e0ac0482700e08c0582201207c0481d00e06c0381901205c0481500e04c0381101b5ac06d6702b1ac06c5b01b14c0eb6b03ad9c06b5f01ad6c06b5701ad4c0ab4f02ad0c06a6b01a99c05a5701695805a5501a93c0aa4e01a90c06a4201a8fc06a3b01a8dc06a3301e5ac0796a01e59c0e96601657c0595e0165740794f01e50c0793f01e4ec0793701e4cc059270164980386b03a1a8048670221980485f00e16c0485700e14c0484f0221380384302a1080483f00e0ec0483700e0cc0482f00e0ac0482700e08c0481f00e06c0481700e04c07d6bc3d59f0e46b02b16c07c53c30dac10b6701ed7f0a35b042d5c07b53042d3f053430229ac05a6701697c05a5d02296eec25a01695f0325601695405a4fb3c93808a43ad890805a3f0228ec05a370228cc0796bc085ab01167bd85980595f0165780595d02a53ef014e01e50eaa1420424feee13e01e4ec1093701e4cdb91320224beed12ebb04b40386b61c1a8048675b41980485f00e16c0485700e14c0484f534138038434281080483f00e0ec0483700e0cc0482f3b40b80382b01209c038231780880481f0120740381b00e064048170120540381300e0440ae7502b5d407b6e016da806b66016d8807b5e016d7407b5c016d6805b59016d600ab56016d540eb54016d4805b51016d4005b4d0329640aa51b588e405a310165b8079620165780595d01657005959016554079520165440a9500165040592e8404880485d00e1640485500e1440483d0160e80383900e0e0058360120d40483400e0c40581e01604805e7c016de006b740165f00383802b9f80ad69ba4df805b7d04adf005b7a016de405b7801add805b7501add005b72016dc405b7001ed7805b5a01ad5805b52016d340ca790329c6d42390168c40597e0165f40597c0165e405975ba05c80597104a5c00595e02a548059410164ba0e1220121f4038790121d4038710120f40583a00e0e4038380160d8048350120d003831016078058120175b80fc6f01b1b40fc6b01f1a40fc6701b1940fc6301f1840fa6f0329ac09a6903e99c0ca63026986dc24f03292ed824703290c0595501653c0594b01651c059430164bc0592b01649c059230121bc0486d00e1ac0f86a00e1a40386801219c0b8660121940486400e18c0386101213c0384b01211c038430120bc0382b01209c0382301207c0581e00e06c0481700e04c0581201f5b805c6901f16409a690269840596d0165a4059650165840486d00e1a40486500e1840581e01604807d6b01f59c07c6b01f1a807c67b9519805c5f01717805c5d0329aedf26701e97c07a5b01e95c07a5301e93c07a4b02692407a4701e90c07a410165ac0596701657c0595d01656c059570165540594b0165240592f0164ac0592701648c0386b0761a8048670361980485f00e16c0485700e14c0484f0121340384b00e124048470121140384300e1040482f00e0ac0482700e08c0481f0160780381b01205c0381301604806d6b03b5a806d6701b59806c6b01b19c05c5f01717805c5d0329ac0ea6701a97c06a5b01a96406a5701a94c09a5101a93c06a4b01a91c06a430165ac0e96a01659c0596601654c069520165440594f0165380594d01651c0594501650c069420164bc0592b01649c0592300e1ac0e86a01219c0d86601217c0485d00e16c0385901215c0485500e14c0385101213c0384b01211c038430120bc0382b01209c0382301207c0581e00e06c0481700e04c0581201adb005b6804ad9005b60b84d7006b540225a005964042540038380120d2e157c01f5c2e047c01f1c009a480165f012970 17 131071 7 127 11 2047 22 4194303
def cc_40_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0e525bd08cf4212c27c115db2a74451be266ca5d8dca60a596f2756ca13e3a4515101263a0c8e585324e4b920286bca180274249c0222e846f39162b436450590001a9002080001 0x7d6e0171a407c5902ada40ab610269a409a61042954059590165180593e0224c80486d00e1a40486500e1840883e02a0c80581e01604807d6b01b59c0ac6b01b16c07c53032dac10b6701ed7c06b5b01ad5c07b5302ad3c0ab430169ac05a6701697c05a5d01696c06a5a01695c05a5601695405a4f01693805a4302290805a3f0168ec05a370168cc0796b01e5a807967c785980595f0165780595d01e53c0a94e01e50c0794201e4fc0993e01e4ec0793701e4cc079320164bc0592e01a4b40386b0561a8048670221980485f00e16c0485700e14c0484f0221380384302a1080483f00e0ec0483700e0cc0482f0160b80382b01209c038230160880481f0120740381b00e064048170120540381300e0440ed6b01b59f3546b01b16f34453cc8dac10b67042d7c06b5b01ad5f31353042d3f2c3430229af2b26a01699f2a26601697f2925e01697405a5701695408a53bb094805a4f02290c05a3f0228ec05a370228cc0696bca05a80e967c90598059570165580595504a53f2014e01a50ead1420424ff1f13e01a4ec1093701a4cdc81320224bf1d12ebb04b40386b6281a8048675c41980485f00e16c0485700e14c0484f540138038434381080483f00e0ec0483700e0cc0482f3b80b80382b01209c038231840880481f0120740381b00e064048170120540381300e04406d6501719406c5b01b1680fb6901ad6c0eb5303ad2c0eb4903ad0c0fb410329a40ea5f01a96c06a5703294c0ea4f03292c09a4903a91c0ca430269040fa3f0328cc0596501657c0595b01654c0594f0165340593f0164cc0592f0164ac0592701648c0485f00e16c0485700e14c0484f02e1380484d0121300384b00e124048470121140384303a1080384100e1000483f02e0f80383303e0c80482f00e0ac0482700e08c0481f0160780381b01205c038130160480ad6b01b59c06c5a03edac0fb6a03ed9c0fb6601ad6c06b5a016d340ca6b03e99c0aa5f01a96c06a5702a94c0ca4103e8fc0ca3b0268e40fa370328cc09a310165ac0f96a01659c0596601657c0595e01656c0595302a5480594d0164fc0593d0164bc0592b01649c0592300e1ac0f86a01219c0d86601217c0385b01215c038530120fc0d83e0120f40483c00e0ec038390120dc0483500e0cc0f83200e0c4038300120bc0382b01209c0382301207c0581e00e06c0481700e04c0581203b9e805e760175b806d6d01b16807b7a03add805b6e01edb412b6c01ad3405a690469840ca3901e8c40e97a0165d80596e0165b40595e016564069520165440593d0164e40593103a1e80d8760161b80486d0121b0038690121940586200e184038600120f4038390120d4038310160780581201b1680fb4903ed0406a5a0169280ca320165780595903a548059510165340592d012134038490121140384102e0f80f832016078058120175f405d7c0175c71857001b1f407c710171780ec5d03edc405b5903ed4405a5a01696006a4a0328c80597d0165c40595e0165740594e0165240e9420165040592d0121f4038710161780485d012170038590121540585200e1440385002e0f80f832016078058120275b806c6d01b1940fb6903ed8405a6902696406a4a01a9180fa3e0268c80596d0165940592d0164940486d00e1a40486500e1840b83e03e0c80581e0160480ed6b01b59c0fc6b01b16c11c53026dac06b5b01ad6806b56026d4c11b4e026d0c09b420269ac09a6a02699f1626601a96c06a5a01a95c06a5602694c09a4f04693809a4302690805a3f0168f805a3d0165ac0596701657c0595b01655c0595301653c059430164fc0593d0164d4059330164bc0592d01649c0592501648c0386b6241a80486705e1980485f00e16c0485700e14c0484f046138038430461080483f00e0cc0482f0120b40382b00e0a4048270120940382300e0840481f0160780381b01205c0381301604806b5a02ad080ea6a03a99805a5a02a9380aa4203a5a805966016578069520164b40e86a03a1980a84e02a1080482d00e0a40482500e0840581e0160480ee7a0179d805d6e01b5b40ec760171bb1446c01b17805b6902ad840ab4901a9680aa3203a5e8059760165b80596d0165780595901a548059510165240594503a1e80e8760161b80486d0121b0038690121940586200e1840386000e1240484502a0f80a8320160780581203f9e805e760175b810d6d03edd805b6e046db005b66016d9007b5e01ad580ca7a01698811a6002a9480f97a0165d80596e0165b40595e0165640a952016544059390164d40592103e1e80d8760161b80486d0121b0038690121940586200e1840386000e0e4048350160780581201717c05c5e02317405b5b016d6405b5303ed4406b4b03ad0c05a5f01696c05a5701694c0ea4f01a92c06a4703290c0fa3f0328cc0596501657c0595e03e5740e94f01e5380694b02250c0794203e4fc089330324bc0892b03e49c0892301217c0585e00e16c0485700e14c0585201213c0384b01211c038430120fc0b83e00e0cc0f8320120bc0382b01209c0382301207c0b81e00e06c0481700e04c0f8120175af1b56a01759c05d6603b1ac06c6701717c05c5ebb51740fb6b016d6c05b59016d4f1a35101ad2f193430329af1726701697c05a5b01696405a5701694f15251c4c93c06a4b01a91c0ca43c488fc0ca330165af1116a01659c0596601657c0595e0165740594f0165380594b01652405943c0c508059410164fc059330164bc0592b01649c0592300e1ad8806a01219d6f06601217c0585e0121740485c00e16c0385901215c0485500e14c0585200e1440385001213c0384b01211c038430120fd4e03e00e0cd0d0320120bc0382b01209c0382301207c0581e00e06c0481700e04c0581201b9f806d6901b1e40ac7101ade40cb710169f406a790169d405a5d01a96806a560169540aa4e02a9080697e01e5f40f97c0165780595d02a53807942bbc4f80793201a4b80692d0121f4038790121d40387102a1380a84202e0b860022012074038190120540381101f9e40ad6a01f1b806c6a01b19807c62032d240cb410169b40aa6a02a99805a6501693408a4901691408a410165b80596d02a576f515c03e5380a94dbcc5300a94a01e5240794803e5180a94503e5100a94201e504079400464f80a93203a4b80a92d02e1380484d012130038490121140f84200e1040384002e0b80f8220120740381901205403811bc85701894c01e5201194401e5000cc6a03b19810c5e03314807b6e01ada806b6601ed8b0d35e032d4805a6d03a9a80ca660169940ca5e04294805a4d01691405a3d0228e405a350228c40596e0165b6f115e0425480994e0325340994c042514099420264f80c93d0264f00c93a01e4e4079380324d8109350624d00993201e4c4079300324b80e92d02e1781b8520120f4038390120d40383102e0b80c8220120740381901205403811032da80eb6601ad7806b5203a9a80ea6601697805a5202a9380aa420168f805a3201a5680695602a5380a9420164b40592503a1a80e86602a1380a8420420b80482d0120b0038290120941b82200e084038200320780c8120331e80ec7601b1b806c6201ade80eb7602ad7806b5201ed3806b4d0169b406a6a01a99805a6502a9780aa520168f408a390168d406a3101e5e80e9760165b80596d02a578079520265380794201a4d807935c2c4d00692e01a4b40e87a03a1d80a85e02a1480483d00e0e40483500e0c40c82e0320880481d00e0640481500e04406d7c01f5c005a7c0229c30917c01e5e2f917401e5c2f81640120b003820032da810b6601ed7807b52c1c9aaf926601697806a5a01a95805a5201e8e40a95a02a55808941042500089390224c40592d01a4a40592501a4841b86a0361980d82e0120b40482c00e0a40482506e0880382100e0800c81e0320480cc7a0431d807c6e01f1880cb7ac20dd807b6e01ada806b6601ed8805a6d02a9a80aa6601699408a5104294008a4902290405a3d0228e405a350228c40a97abdc5d80596e0165b40994e01e5240994201e504099400264f80a93d0264f00a93a01e4e4079380324d80a935c184d00993201e4c4079300324b80a92d06e1e80d8760120f4038390120d4038310320b80c822012074038190120540381103b16c0ec5701ad6c06b57016d3c05b4b016d1c05b4302a96c0aa4b02a90c06a3b01a8cc0c95b03a55c1094f03252c1094703250c0693f01a4ec0693701a4cc0a92f02a48c0385b03a1680485703a1580484f00e12c0484700e10c0483f00e0ec0483700e0cc0482f02a0b80382302a0880481f00e06c0481700e04c05d6b01759c06c6b01b19c05c5f01717806c5d02adac05b5b016d6405b5302ad4406b4b01ad0c0ca6b03a99c05a5f01696c05a5701694c06a4f01a92c06a4701a90c0aa3f02a8cc0796b01e5a80796703a5980595f0165780795dc105700594f0165380594d01e4fc0793301e4bc0792b01e49c0792300e1ac0e86a01219c0e86601217c0585e00e16c0485700e14c0585201213c0384b01211c038430120fc0a83e00e0cc0a8320120bc0382b01209c0382301207c0381b01205c0381301f16c07c5301ed7c07b5b01ed5c07b5302ad3c0ab4301697c07a5b01e96805a5701e95805a4f02a93808a4302290805a3f0228ec05a370228cc0796501e57c0795e01e5740794f02a5380794301e5080793f0264f80793b01e4dc0793301e4c80792f0224b80792d01217c0385b01215c0385301213c0884e00e10c0a8420120fc0383b0120dc038330120bc0882e00e0ac0482700e08c0882201207c0481d00e06c0381901205c0481500e04c0381101f9f805d7901f5a40ac7902b1c40cb79032dc410b6501a9e408a6901697407a5a01e95805a5502a93808a4201e5a4079680165780595d02a538079420424f80793a0424d8079320224b80792d03a4b00487d00e1e40487500e1c40884e02a1080882e0220880481d00e0640481500e046f447002ad92f4478 18 262143 7 127 11 2047 22 4194303
def cc_40_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x87caa0aa982016018d80405f49973739baa66435177b259299620551add2d334ae0d270949c011a993eef8deba30ae0a045208f07c8b1f0047887168f4509313814490a0a5000052 0x1b5f407d710171f74047c0171c405c7004317805c5d03edc40fb49016d040ca5a01692b3b2480328c80597d0165f005971cfc5c00e95a01656405956016544059460165140593e03e4c80592d0121f4038710121340584a00e12403848016118048450121100384102e0f80f8320160780581203b9e806d6d0171e80ec760171b70b46c01b17805c5d02ad840ab49016d040ca7a01a9480596d0165840695a01656405956016544059460165140593e02a4c80e87a03a1d80486d0121b00386100e1800484d0161280384900e120058460121140484400e1040a83e02a0c80581e01604809b700429f006a780269c33a26401f1840fb610269b40fa3e0268c80596d0164f80f9320164b40b83e03e0c80581e01604807d600275b807c6901f1873a45503eda40fb6103ed6405a690269640fa3e0268c80596d0165940593e03e4c80592d0164940486d00e1a40486500e1840b83e03e0c80581e01604807d6bcf159c0fc6b02b16c07c53026dac09b6acecd9807b5e026d6c07b5301ed4811b4e026d0c09b420269ac09a6a02699f3926601e97c07a5e02696c07a5301e94809a4f04693809a4302690805a3f0168f805a3d0165ac0596701657c0595b01655c0595301653c0594e01650c119420164fc0593d0164d4059330164bc0592d01649c0592501648c0386b6301a80486705e1980485f00e16c0485700e14c0484f046138038430461080483f00e0cc0482f0120b40382b00e0a4048270120940382300e0840481f0160780381b01205c0381301604805d7a03f5d80ad6e0175b40fb7601edb806b66016d7805b5c016d5811b540329e807a6201696811a5802a5a80596901659805961016558059550164e4059350164840f87a0361d80485d0161680385900e160058560121540485400e144038390120d40581e01604807d6bd0d59c05c6b0171a805c67d0919805c5fc7517805c5d03edac0ab5b01ed4c05b4bd04d2405b43016d040ca6bcf899c07a5f03296f3d25701e94c05a4f01692f3824901691c05a430169073723f0328cc0596b01659c0595bca45680595901655c0595601654c0595101651c059460165140593f0164f805933ae04c80592f0164ac0592701648c0386b62c1a8048675c81980485f00e16c0485700e14c0484f0121340384b0161280384900e12004847016118048450121100384300e1040483f5440f8038334440c80482f00e0ac0482700e08c0481f0160780381b01205c038130160480ae7901b5a807c6e01b1a806c6601f1880cb49032d040aa6e0169b405a6502a98805a4d02292405a450229040e975c9c5d0059660165940f94e03a5372314c03a5280694901a5200f94603a5140f94403a5080694101a5001193e03a4c80a92e02a4b40b84e0121340484c00e1240484503e1080384100e1000b82e03e0880481d00e0640481500e04406d6a01f1e80ec7601b1740cb4901ed040ea7a03a9d806a6e0169b405a6501a98805a4d01691407a4101a5e80e9760165980596501e5180694503e5101193e01a4c80792e01a4b40e87a0361d80484d00e1240484500e1040d82e04a0880481d00e0640481500e0441894c01a5201194401a5000993c01b1a806c660431780cc5201edb806b6a01ad9807b62cccd780cb520329b805a6d0169940ea6201693405a450168f408a390168d408a3101659805965c885780e9520265380c94d0265300e9450265080993e0324f40993c0324e80693901a4e00c93603a4d4189340264c80693101a4c00c92e03a4b40b85e06e1480483d00e0e40483500e0c40b82e0320880481d00e0640481500e04406c6a01b1980ac5e02b14807b7a03add80ab5e01ed4806b4e01ad340ea7a0329d806a6e0169b405a6501a98805a3d0228e405a3501e8c40697a03a5d8059660165940a95e01a5480994e01a5080793601a4d71413401e4b80692d03a1e80e87602a1780a8520120f40783a00e0e40383801e0d8048350120d0038310320b80c822012074038190120540381101e5a00386801219006d7c01f5c008a780169d33017c01a5e32617401a5c00993c032da810b66cb89ab2626601e97805a5a01695807a520425a80c966022504089390224c40592d01e4a40592501e4841b86a0361980482d00e0a40482500e0840c81e0320480cc7a0431d80ac6e02b1880cb7acbcdd807b6e01ada806b6601ed8810a7a0329d80aa6e0169b405a6502a98808a5102292408a410168f40ca3a0228e408a380328d805a350168d008a310425eb25176016598059650265380c94d026530109450265080993e0324f40993c0324e80693901a4e00c9360424d72d1340264c80693101a4c00a92e02a4b41b87a0361d80483d00e0e40483500e0c40c82e0320880481d00e0640481500e04406c5b03b14c0eb5f01ad6c06b5703ad4c10b4f042d0c08a6501695c05a5601695408a4f04a93806a4302290808a3f01a8ec08a3701a8cc0596502257c0795e022574069570225540895301e5480894f02250c0893f0224ec089370224cc0892b01e4a80485f00e16c0485700e14c0484f0221380384304a1080483f00e0ec0483700e0cc0482f00e0ac0482700e08c0481f0220780381b01205c0381302204805d6e0171ac05c6901719c05c6301f18405b6b016d8c06b4b03ad0c05a6f0169ac05a6701698c0ea4f01a92c06a4703290c10a3f0328cc0596f0165b80e96d01651c059460165140e93fc844f80693303a4c80c92f01a4ac0e92701a48c0486f0161b80386b01219c038630161880484f00e12c0484700e10c0483f02e0f8038334400c80482f00e0ac0482700e08c0481f00e06c0481700e04c06d6b01b59c05c6b0171a805c6703b19805c5f01b17805c5d02adac06b5b01ad4c05b4b016d0c0ca6b03a99c06a5f01a96c06a5701a94c05a4f01692c05a4701690c0aa3f02a8cc0696b01a59c059570165580595501651c0594601a5170414401a4fc0a93e01a4cc0693201a4bc0692b01a49c0692300e1ac0e86a01219c0e86601217c0385b01215c0385301213c0384b01612804847016118038430120fc0a83e00e0cc0a8320120bc0382b01209c0382301207c0381b01205c0381301b16c06c5301ad7c06b5b01ad5c06b53042d3c10b4301697c05a5701a94c05a4f02290c05a3f0228ec05a370228cc0696501a55c0695601a5540694f04a5380694301a5080693f0264f80693b01a4dc0693301a4c80692f0224b80692d01217c0385b01215c0385301213c0884e00e10c128420120fc0383b0120dc038330120bc0882e00e0ac0482700e08c0882201207c0481d00e06c0381901205c0481500e04c0381103b18806c5a01ad8806b5a01ad58089390224c40b83e03e0c80b81e03e04805c6c026de00ea7c0269e3262740269c00892801649006d6e01719c05c6501b1540eb6bc8cda40eb6303ad872735901ad2c0eb4303a9bc0ea6b0269a40ea6703a98c09a6103a93c06a4b01a91c0ea430428ff252330225ac079690225640594f01651c089430164fc089330164bc0892b01649c089230121bc0486d00e1ac0386901219c0486500e18c0386101213c0384b01211c038430120fc0b83e00e0cd0f0320120bc0382b01209c0382301207c0b81e00e06c0481700e04c6201201b16812b6501ed7805b5a016d5807b5203ad3409a390268c40593d01e4e40593501e4c40483d00e0e40483500e0c40b81e03e04809b4006293009a4804a91009a400175b805c6901f18405b6201ad2805a6201692806a3d0161b80586202b5ac06d6701b16812b6bc8cda812b6704ad9805b5b016d6806b4dc889ac10a6702a97c06a5b01a95c0aa530428fc12a3b0268e410a3704a8cc09a310225ac1296a01659f2116601657c0a95e01655c0895302a548089410224cc079310164bc0892b01649c0892300e1ac1d86a01219c0d86601217c0385b01215c038530120fc0483d00e0ec038390120dc0483500e0cc038310120bc0382b01209c0382301207c0d81e00e06c0481700e04c1281203b5ac06d670471ac06c5b04714c09b6b026da810b6601ad6c06b5a01ad5809b53042d3809b43026d0809a6b0269a809a6704299805a5b01696806a5701695809a5302693c10a4e02690c09a4201a8fc06a3e01a8f40896b01659c0595f01a56c0595702254c0594f02250c0593f0224e4089330224c40592f0224ac0892902248c0792100e1ac1b86a01219c1086601217c0385b01215c0385301213c1084e00e10c118420120fc0383900e0cc038310120bc0482d00e0ac0982a00e0a40382801209c098260120940482400e08c0382101207c0c81e00e06c0481700e04c0c812 18 262143 7 127 11 2047 22 4194303
def cc_40_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa805cd0e22d7716808708c26261203090081863f039e526dea86ec1346619c0ecd81664132e098b18b32558032c0015e04a88d4c501cf28d52455aa19e204b0813240013 0x5d6e0171a407c610165b80896d0165180586e00e1a40586200e184038600179f805d7e01b5f76457c0175e405d750175c807d7101f5c005c72d8d1c00ec5a016dfb6237dd84df005b7a016de405b78016dd805b75016dd005b7201edc407b7003ad3405a790469c40ca390328c40596903a568059560164f75f13a0164e75e1380164d8059350164d0059319e04a8059260161f80487d0121f0038790121d40587200e1c4038700120f4038390120d4038310160780581204716c11c53d54d7809b5b026d4c09b52046d3809b43026d0809a5f01e97809a5b01a96809a5701a95809a5301e94809a4f04693809a4302690805a3f0168f805a3d01657c0595b01655c0595301653c0594e01650c119420164fc0593d0164d40485f00e16c0485700e14c0484f02e138038430461080483f00e0cc0482f0120b40382b00e0a4048270120940382300e0840481f0160780381b01205c0381301604805c5d01716405c5501f1475b359d5cd440ca320164f810932012174038590121540385102e0f81b83201607805812d611635735803ed500ca400268c0129580165500483c00e0c003830d611c00ab7c016de005b74d5cdc011a700425000593c0224c00487c00e1c01b84002717811b4901a96806a5602691411a3e0268c8059450164f81093202e0f811832016078058120175b805c6901f18405b6904ad840ca320165b80896d0165280594604a4f8089320161b8038690161880386100e1800883e04a0c805e7e01b5f405d790175d407d710171fb5a47c0171d805c7403317805b79d64dc7563490169cb552700329680ca320165a40e95a01655805949d50520059450165100593e0424c80587e0121f40487c00e1e4048750161c80387100e1c0038490121140b83e06e0c80581e016048038380120d005c5e01b16805c5601714b52349d34d040ca520165a40695a0165580593e0424c80b84e0121340484c00e1240484506e1080384100e1000b83e06e0c80581e01604b4f46003edb34d3600121b0038600120f0038300164d0038580121500483c00e0c34f470d38df005b78016dd34d370042500089380164d00487c00e1c00483c00e0c005e7e0175e805d780175cb5157001b1f405c790171d407c7103317405b79d40dc74c351032908059690165740595101a528059460164f8109320161f80487d0121f0038790121d40587200e1c4038700121740485c00e1440385002e0f81b8320160780581201adb011b64d24d7006b540269a00ca5001217003850d255f007d70d211f005c780171d007c700469c0089480165100487c00e1c00384801211005e7ed295f405d790175d40ad71016df811b7c016dd805b74d1cd780eb560169c811a7003294805969042568059560164e4059350164840587e0121f40487c00e1e4048750161c80387100e1c0038390120d40581e01604805d6e0171bf6846d0171ac05c6901719c05c6501718f67461016dac05b69016d8f66361d94d2f5d3430169bc05a6b0169a405a6701698f5c261d4c93c0ca4bd2c91c0ca43d188fc0ca330165640594f01652f2a14a01651c0594601650c0593f0164f805933ae44c80592f0164ae7712a01649c0592601648c0486f0161b80486d0121b00386b00e1a404867012194038630161880386100e1800484f00e12c0484700e10c0483f02e0f8038334480c80482f00e0ac0482700e08c0481f0160780381b01205c0381301604806c6902ad640ab5102696409a510165640694a0165180593e02a4c80485d00e1640485500e1440a83e02a0c80581e01604806e7e01b5a406c7e0171f74447c01b17805c5d01ade40ab7102ad2405b4101a9e40ca71cf092405a410165e4059750165c40695a01656405956016544059460165140593e02a4c80487d00e1e40487500e1c40484d0161280384900e120058460121140484400e1040a83e02a0c80581e01604805d6e01f1ac07c6901f1640fb6b03eda40fb6303ed840ab4b01ed0c0fa6f0329ac09a6903e99c0ca6302698407a4f03292c0ea4701e90c0fa3f0328cc059670165940595501652c0e94a01651c0594601650c0593f0164f80593303e4c80592f0164ac0592701648c0486f0121b40386b03e1a80386900e1a00486702e198048650121900386300e1840484f00e12c0484700e10c0483f02e0f80383303e0c80482f00e0ac0482700e08c0481f0160780381b01205c0381301604807d6b02b59c0fc6a01f1480ab6b03eda80ab6702ad9807b5301ed4805b4d0329ac0fa6701e97c0aa5b02a95c07a530329040aa3f02a8ec09a3902a8dc0aa330268c40596b01659c0595b01655c059530165340593f0164f40592f0164ac0592701648c0386b03e1a8048670361980485f00e16c0485700e14c0483f02a0f80483d0120f00383b00e0e4048370120d40383302a0c80383100e0c00482f00e0ac0482700e08c0481f0160780381b01205c0381301604807c5103ed640fb510328c80595d016524059410164f80f9320164b40485d00e1640485500e1440b83e03e0c80581e01604808c5e0171740fb49016d040ca3201a568069560165180894503e4f8089320164b40584a00e12403848016118038410220f80f832 17 131071 7 127 11 2047 22 4194303
def cc_40_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x90c063e89880f6004079cc9ce3272821ae386a031893e61421683a5171525c048425200246c28ff38386ecbfc426b28930f1cd0050c50d2e019b6052280a9402608038c00c040006 0x67020df91c009b700229e005a740325f00697801a5d0089701980837f56bdf559c09b6b026d6c09b530229ac08a6a01699c0ca6601697c08a5b02296805a5703295808a530168fc09a3e0228cc08a320225ac0896a02259c0c96602257c0795e02256c0695a02255c0695602254c079520224bc0892e0224b40386b0561a8048670221980485f00e16c0485700e14c0483f00e0cc0482f0220b80382b00e0a40482700e08c0882200e0846502001207c0481d00e06c0381901205c0481500e04c03811f655afca567026dafc936af20d9bc335e026d6c09b53f00d4809a6befc9abb7267e8c99b9a25fe5897809a5be5496b88257e1895809a53e0094b7316b03259c0c95fcb056c0c957c1454ebb1410264fe7c1390264ce111310264bc0592d0324af7c12903249c0592502648da912100e1ad8d06a01219c0d86601217c0385b01215c038530120fc038330120bc0482d00e0ac0382901209c0482500e08c0382101207c0d81e00e06c0481700e04c6401203b5880ec5d032d240cb410169d406a6a01a99806a4e01693405a4c02292405a4501a90808a4102290012a3a03e8d80597501e5b80696a01a5980796201a5380e94d01a5300a94a0225240894802a5180f94502a510069420225040694003e4f811932012134038490121140384102e0b80f82202e0780481d012070038190120540f81200e0440381003b5a80ec5d032d240cb410169d40ea6a03a99805a4d04a92808a490229200fa4601691405a4402290412a3a03e8d80597501e5b80696a01a5980796201e5380f94d01e5301294a0225240894803e5180f94503e510079420225040794003e4f811932012134038490121140384102e0b80f82202e0780481d012070038190120540f81200e0440381001693008a4003e5300894803e510089400120700381003b1b80cc62de0d780cb52032d380cb4d0169d406a6a01a9980ca5e04294805a3d0328e808a390228e00ca360168d405a340228c40597501e5b80696a01a59807962dc0578109520265380994201a4f80c93d01a4f00c93a0224e4089380324d80f93503e4d0069320224c40693002e1781b8520120f4038390120d40383102e0b80c82202e0780481d012070038190120541081200e0440381003297005a4c0229036f15c03e5300894802a5100894001213003840012070038100331a80ec660431780cc52dd8d780cb52032d380cb4d0169d40ea6a0329980ca5e04294805a3d0328e808a390228e00ca360168d405a340228c40597501e5b80696a01a59807962db8578109520265380994201e4f80c93d01e4f00c93a0224e4089380324d80f93503e4d0079320224c40793002e1781b8520120f40c83a00e0e40383802e0d8048350120d00383102e0b80c82202e0780481d012070038190120541081200e0440381002296005a5401e5700895803e55007950012070038100431b80cc62dd0db80cb6a03ad980cb620169d410a6a03299808a5104294008a4904a92008a410168f40ca3a0228e408a380328d805a350168d008a310165d40a96e0425a80f96602a5880994e02252409942022504099400264f80c93d0264f00c93a0224e4089380324d80f93503e4d0099320224c4089300120f4038390120d40383102e0b80c82202e0780481d012070038190120540f81200e0440381001f17c07c5e01f17407b5b01ed4c07b4b02ad2407b4301ed0407a5f01e96c07a5701e94c07a4f01e92c09a4901e91c07a4301e9040aa3f02a8cc0795b01e5680895901655c0795601e54c0795101651c079460165140593f02a4f80893302a4c80592f0224ac0592702248c0485f00e16c0485700e14c0484f0121340384b01e1280384900e1200484701e118048450121100384300e1040483f02a0f80383302a0c80482f00e0ac0482700e08c0481f02e0780381b01205c0381303e04806c5f01b17806c5d01ad6c06b5901ad4c0fb5101ad2c06b4301a97c06a5b01a96406a5701a94c09a5101a93c06a4b01a91c06a4303e8fc0fa3301657c0595d01653c0694b01a524069430225040593f0224cc0592f0224ac0592702248c0485f01a1780485d0121700385b00e164048570121540385301a1480385100e1400484f00e12c0484700e10c0483f02e0f80383303e0c80482f00e0ac0482700e08c0481f02e0780381b01205c0381303e0480fa4c01a92012a4401a900089280164901b85000e1200484401ed1003830dbc9700fa4c01e92012a4401e9001b85000e1200484400e0a00482403ed7c07b5e03ed6c06b5a03ed5c06b5603ed4c07b52022d3410a5fdc096c10a57db894c0fa3f03e8ec09a3903e8dc0fa330268c40595f02256c0595702254c089410164bc0892b01649c0892301217c0385b01215c0385300e105150400120fc0483d00e0ec0f83a00e0e4038380120dc0b8360120d40483400e0cc038310120bc0382b01209c0382301207c0b81e00e06c0481700e04c0f81203f16c0fc53026d6c09b53026d0c09a5f01e97809a5b01a96809a5701a95809a5301e94809a4f03e93809a4302690808a3f0228f808a3d01657c0895b01655c0895301653c0c94e02250c0f9420224e4089330224c40485f00e16c0485700e14c0484f02e1380384303e1080483f00e0cc0482f0120b40382b0260a80382900e0a004827026098048250120900382300e0840481f02e0780381b01205c038130320480fc5b03f14c10b5f042d6c10b57042d4c0fb4f03ed0c05a6501697c08a5b02296805a5703e95808a5301693c0fa4e02290c08a420168fc08a3b0228e805a3703e8d808a330165940895f03e5780895b0225680895703e558089530225480894f03e538089430225080893f03e4f80893b0224e80893703e4d8089330224c8038650501900385f00e16c0385700e14c0384f03e1380384300e1080383f00e0ec0383700e0cc0382f0220b80382d02e0b00381f0120780381d0120737a45bde514c10b5fddcd6c10b57dd4d4c10b4fdccd0c05a6501697c08a5bcac96805a57c4495808a5301693ed124e02290eba2420168fc08a3b9ec8e805a378fc8d808a330165940f95fdc85780895bca05680f957dc455808953c085480f94fdb453808943ad45080f93fdb04f80893b03e4dc089338084c80485f00e16c0485700e14c0484f02e138038434501080483f00e0ec0483700e0cc0482f02e0b80382b01209c0382318c0880481f02e0780481d0120700381b00e0640481701205403813dac0480381100e04006c5a016d6806b4d0268e409a310164f4059390164d4059310120f4038390120d4038310160780581201715c05c5601715406b5bda4d6406b5301ad4406b4b01ad2406b43d90d0406a5f01a96c09a5901a95c06a5301a94406a4f01a92c06a4901a91c06a430329074a23f0328cc0595b0165640594f01653405947016514059430164fc059330164bc0592b01649c0592301217c0485d00e16c0385901215c0485500e14c0385101213c0384b01211c038430120fc0b83e00e0cd130320120bc0382b01209c0382301207c0581e00e06c0481700e04c0581201717c05c5e01717407b5b02ad6407b5301ed4407b4b02ad2407b4301ed0407a5f01e96c0ca5901e95c07a5301e94407a4f01e92c09a4901e91c07a4301e9040aa3f02a8cc0595f0165740595b01e568059570165580595501652c0794a0165240593f0164f80593302a4c80592f0164ac0592701648c0485f00e16c0485700e14c0484f0121340384b00e124048470121140384300e1040483f02a0f80383302a0c80482f00e0ac0482700e08c0481f0160780381b01205c0381301604b6345203ed7c07b5e03ed6c06b5a03ed5c06b5603ed4c07b52016d375925f03296f5025703294c0ca4103e8fc0ca3b0268e40fa370328cc09a3101657c0595b01655c059530165340592f0164ac0592701648c0485f00e16c0485700e14c0483f02e0f80483d0120f00383b00e0e4048370120d40383303e0c80383100e0c00482f00e0ac0482700e08c0481f0160780381b01205c0381301604805e7e0175f806d7d01b5f005d790175d405d7201f5c40ad7003b14805b7e02adf40ab7c016de805b79016de005b76016dd405b74016dc806b7101adc00eb4d0169e411a710328e40ca310165a40695a0165580593e0164f40593c0164e40593501a4c80593103a4c27a12a0164980587e0121f40487c00e1e4048750161c80387100e1c00483d00e0e40483500e0c40581e01604806c5201ad580fb5501ad340ca390328c40593d0164d40581e0160480fc5d01b16806c5603f15406b4d016d2805b46016d1405b440328e40ca310164f76013a0164d8059350164d00b84e03e1080581e01604806c60016d9005c5502696409a510165667912a0164980485d00e1640485500e1440581e0160480593401f5c360470016de007b700164d003870 18 262143 7 127 11 2047 22 4194303
def cc_40_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c8046206310116057f57bfa01f510f30f6b9c2e6ed6d0cb6805a02ac8116400af0657802ae1d5700ab015344a8e19126a74a929e114a088b34438419510927007840007 0x1f5839e57c01f5c39d56401b1d39c46402b9eba167602b5eba05760275b809d6d026deb9f376026da407b62026d8409b600269eb9b2760269a809a690269a00aa6601e98809a6101e9800aa5602695406a540165740c9590165540a9510325040c9390264c40992d0324a40c9250264859207a0361d80485d00e1640485500e1440482d00e0a40482500e0840c81e03204807d6ee651b807c6d01f16409a690269840b81e1b004807d6e01f1a407c590269a409a610165b408969016594089610121b4038690121940386102e0786b01201f5ac07d6a01f59f9856601f1ac07c6a01f19f9746601f17c07c5e01f17409a6b01e96c09a5901e94c07a51dd05ac0c96701e57c0795b01e55c0795301e53c0594d01e52c0894901e51c0594501e50c079410264bc0992300e1ad9106a01219c0d86601217c0385b01215c0385301213c0484d00e12c0384901211c0484500e10c038410120bc0382301207c0d81e00e06c0481700e04c6a01201b5ac06d67026dac09b6a03ad9806b5e01ad4c06b5201a9ac06a6a01a99c0ea6601a95c06a5601a95406a4d01a8fc09a3e01a8f40c96b03259c0695f01a56c0695701a54c0993f0264cc0692f0164b40692b0224a4069270164940692301a4840386b03a1a8048670361980485f00e16c0485700e14c0483f00e0cc0482f0120b40382b00e0a4048270120940382300e0840481f0320780381b01205c0381303204b8e374026d438c27401e9700485c00e1439327c0165f0109700121f003870026d4007a6c02696009a50e411c009b7001a9e009a70e2c99007a5c02b5c38e56802b1c006a480269000485c00e14009d6001f5e38c56801b1f00ac70e2d19009a680269000485c00e1400ab6c026d400aa6c01a96009a500121b39467ae499db9157ae3d5d809d6e0275b409b7ae34dd80ab6e02ad7809b59026d4809b51026d4009a7ae289d80aa6e0269b407a6c02a97806a5a02696406a5802694809a510269400596d0325a4059650325840c9410324e4099310264b40c929032494099216401e80d8760361b80486d0121b0038690121978906200e184038600120b403829012094038210320780c81201b16c06c5701e96c09a5a02695c0ea5601a93c06a4e0269340c95b03255c0694f01a52c0694701a50c0792f0264ac0992701e48c0385b03a168048570361580484f01a1380384b01211c0384301a1080482f00e0ac0982a01209c0982600e08c0481f0320780381b01205c0381303204806d6b03b5a806d6701b59806c6b03b1a806c6701b19806c5f01b17806c5d0269ac0ea6a03a99806a5e01a93806a4b01a92406a4301a90809a41e1c9000e96b03259c0695f0165740695b01a56406957016554069530225440694f01a52c0694701a50c0992f02648c0386b03a1a8048670361980485f01a1780485d0121700385b00e164048570121540385301a1480385100e1400484f00e12c0484700e10c0482f00e08c0481f0360780381b01205c038131a40480486405e15007d6e01f1a407c5901f15409a690269640596d0225a4059650225840c9590325540486de141a80386900e1a00b8660121940486400e1840385963c160048550361500b81e0320480485600e1540c81e00e04807c5b01f15c07c5302696c09a5301e92c0c95f03256c0c95703254c0794f01e52c0794701e50c0992f02648c0485f00e16f8305a01215c0d85600e14c0484f00e12c0484700e10c0482f00e08c0481f0320780381b01205c0381303204807c5b01f15c09a5b01e92c0895b02255c0794f01e52c0794701e50c0892f02248c0385b056168048570221580484f00e12c0484700e10c0482f00e08c0481f0220780381b01205c0381302204807d6b01f59c09b6b01ed6c07a6d01e9ac07a6a01e99f8426601e9978226401e97c07a5e01e97407a4d01e8fc09a3e01e8f40c96b03259c0795f01e56c0795701e54c0993f0264cc0792f0164b40792b01e4a808929e044a00792701e498059250164900792301e4840386b6381a8048670361980485f00e16c0485700e14c0483f00e0cc0482f0120b40382b01e0a80382900e0a00482701e098048250120900382300e0840481f0320780381b01205c0381303204808a580169500795c0225600c95401e54068020 17 131071 7 127 11 2047 22 4194303
def cc_40_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4129009d1e7409d027409a0dd657015bc16b11a42612184061017c25f017c0542d5005401500540150044410043c1036f0d001c60310003 0x26da007a68e7897006a540279c3bd470026dc009a780269c39d25ce2c953bb474ee9193b92440279fbbe57d02b5e79257502b5c7bc565026da409b68ee0d7809b520269a409a68e6c97809a5ae2895809a520165f40c9790165d40c9710325040c9390264c40992d0324a40c9250264840487d00e1e40487500e1c40482d00e0a40482500e0840b81e03204807d7c0275a3b547801b1d3ab464ec5153b557c01f5c006c74e7119006c6cec118007e7ce315f006c6cebd1800c97cecc5c00487c00e1c3b146cec058007d78ebd5d3aa56401b1f009c64eb8d2009a48eb45200c94400e1200484401f5b809d6901f58809d6101f583ab45e01f167aa45201f147a9362ea09b809a69e9c98809a6102e0786e0120329f008a700165d00c9640229e00ca740165f00993c0275bbb646f01b1b7b446b01f1a7b246701b197ac46301f187a645502696409a4b02690c0c96f0165b7a516b0225a40c967016597a41630225840c94fcbc52c0c947c2050c0992f02648c0486f0121b40386b00e1a4048670121940386300e1840484f00e12c0484700e10c0482f00e08c0481f02e0780381b01205c038131b404ba2470026dc009a780269c39d26401a95018c70026dc006a74e7099007d7001f1c006a44 14 16383 6 63 11 2047 22 4194303
def cc_40_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x8687838c792a7120704363f262076200620061c15c565c405ac65ac05985590258c1554e55405387463639f131622e4c2e402e402ace206a1fc21b520c7c0031 0xcb700169f008a70f7c5f00697801a5d0089700235b806c6d01f1a406c6501f184089590121b4038690121940386102207808812f815afde5670229ac05a6701697c08a5b01695c08a530225ac0896a02259fdd16602257c0795e02256c0695a02255c0695602254c0795200e1ac1586a01219c0886601217c0385b01215c038530120bc0882e00e0ac0482700e08c0882201207c0481d00e06c0381901205c0481500e04c03811fb55afea567fa4d9be635ef94d5be426af849481096bd1859f3715f04256f1215704254fdc1390164d61712100e1ad9606a01219c0d86601217c0385b01215c0385300e0e40483501207c0d81e00e06c0481700e04c7601201e9700485c00e1400ae7502b5d407b6e01ed8807b5e026d6407b52026d4409b5001e9b80aa6d01e9b006a6a01a99b9126503a99007a6201e9780aa5d01e9700aa5a02696409a5802a95bda25503a95007a5202694407a50016574109590165540a951af8506801398584c40592ddfc4a4059256bc4840485d00e1640485500e1440482d00e0a40482500e0840b81e1d40480ae7cf4cdf3d137001a9e006a74ea499006a54f585000ad6902ad780ab52f5cd2bd5346ef4997a225d01a96806a56e4095406a4a01a918089490225067f1398544c77e1296b84840382900e0840b81e1d004809e7cf4cdc006a7801a9d3a825401a913d147001a9e006a74e9c99006a540279f007d6c01a9d007c690165b40896901659408961af44c67e1298504840486d00e1a40486500e1840b81e1cc04b9327c01e99007a5cf304a00592400e0a00482402b9f80ad69f611cbd4470f48df809b79f40dc809b71026dc00ab5e02ad4bcf27ef389f7cd27c01a9e809a7901a9e006a76e489d406a74f2c9c809a710269c3bc265e9899007a5ee849779825c01a96806a56e3c95406a5401e9480597d0425e4059750425c6bc1419f44e6121310164b77d129016495ac1210121f4038790121d4038710120b4038290120940382102e07872012026d7c0ab5e026d6c09b57026d4c09b52026d3409a6502697c09a5b02696809a5703a95809a5303257c0c95b03255c0c9530325040993f0264ec0c9390264dc099330264c40992f0164b40992b02649c0592502648c0485f00e16c0485700e14c0483f00e0ec0483700e0cc0482f00e0ac0482700e08c0481f02e0780381b01205c038130320480ac6103e9b79f24f02692c0ea4ae3491c0ea4602690c1296103253c1094b03251c109430424c40992f0164b40c92b03249c0592502648c0484f00e12c0484700e10c0482f00e0ac0482700e08c0481f02e0780381b01205c038131c404807c6901f16418b62eec997ba25501a92806a460225a4089610424c40b81e1c004bc646aeed19809a6aee499807a52022524089410324c59506a0361980d84ef141080c81e03204807d6b02b59fc746602717809a6bee099c09a5b01a9680aa5701a95807a53f109141096b03259c0795f02a56c0a95701e54c129490424c40992f0324ac0c92702648c0386b6501a8048670361980485f00e16c0485700e14c0482f00e0ac0482700e08c0481f0360780381b01205c038131bc0480ea4405e15007d6e01f16409a6d02699409a5502693406a4a01a91809a4503a910089690225840c9550324c7c206a02e1980b81e03204807d6b02b59c07b6b026da809b67f04d9809b4d0269ac09a6701e97c09a5d02696c06a5a02695c06a56026957872540268ec06a3a0325ac0c96701e57c0a95b02a55c079530325040793f0264ec0c9390264dc079330264c40992f0264ac0992702648c0386b64c1a8048670361980485f00e16c0485700e14c0483f00e0ec0983a0120dc0983600e0cc0482f00e0ac0482700e08c0481f0320780381b01205c0381303204809b5b026d4c09a6502697c07a5e02696c06a5a02695c06a5602694c07a5202693409a3f0268f809a3d03257c0c95b03255c0c9530264fc099330264bc0592d0264ac0892902649c0592502648c0892101217c0385b01215c038530120fc038330120bc0482d00e0ac0382901209c0482500e08c0382101207c0b81e00e06c0481700e04c0c812 16 65535 6 63 11 2047 22 4194303
def cc_40_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xce1f66c0b271f9301c940e4a0321098615b45dd2eea5a7b290880e7bd661ab80b5c048a4a1069060482813acd18a98c304599021570b0b437421b010b05008a000080000 0x3eb7007c598126d6fdcda6041b1c0636101569601ed0c04d35806a690134b202692c0752500ea467c447c0268cde091900c96f00b2db0145ac044b480c96700b2cb01058c044b080c95500f29e03a52c064a380794301927eb004cc04c978099230090de0121b401c35bff06a0070d200e1a00243380b8660090ca01219001c3180386100909e00e12c0242380384300907e02e0f801c1991703200905e00e08c0240f80b81e00703601205c01c0988601201b0c802e13003eb480ac6500f6bc01ed4803da5009a390134620164f402c9a80a84e01508402e0f9fe81900b81e10a024fe81000241a3fa34c04b0c8fe41300241e007d690156ca01ad68035ab3fb34d00d47201a8c402c9e80893900b26a0224c405c1f00483d00907800e0e40241abf803200706200e0c005c0f08401200fad602b59dfe235007c520156d6fdcda8055b380ab6600f69a0269ac04d2d809a4101346601a8c5bb0b580c96700f2be02a56c054ab80795301929a02a4fc02c9e80a93b01127202a4dc02c9a80a9330112620264bc04c9180386b3340d401219c06c3300485f0070b601215c01c2980483f01507c0120f40241e00383b0070720120dc0241a80383301506400e0c401c1800482f00704601207c06c0f00381b00902e00e04c41809006d6b00dace03b1ac0362d806c530136d401ad4803535806a6a00d4ce03a99803527811a4e00d48601a9080351e80c96b0192ce01a57c034ad80695700d2a603253c064a180692f00b25a01a4ac0449480692700b24a01a48c0349080386b01d0d401219c0743300485f0070b601215c01c2980484f02309c00e10c08c2100482f00905a00e0ac01c1480482700904a00e08c01c1080481f01903c00e06c0240b80381301902401b5ac036b380ac6b00d8b601b14c035b5806b6700d69e02ad38035a1806b4200f4d601e9a803d3380ea6600f49e01e90c064b580c96700d2be01a56c034ab80695301529e02a50c0349f80693b00d26e01a4cc03c9780792b00f24e01e48c01c3580e86a0090ce03a1980242f80385b0090ae00e14c0242780a84e00708602a1080241f80383b00906e00e0cc0241780382b00f05401209c03c1300382300903e03207801c0d80481700702603204802d3e008a700192f801a5e002cba00897000903800e04003eb5bf35670258d602b16c03e29809b6b0136b601ed4c085a7009b430196840229ac04535005a670194cc01697c03d2f008a5b00b4ae01e94c03d29005a4f0114860168fc04d1f008a330114640225ac044b50089670192cc01e57c044ad80595a00b2ae016558044a780c94e0112860225080449f80993e01126601a4c803c9780792e00f25a00e1ac0ac350048670110cc01217c01c2d8048570070a601213c044270038430250840120fc01c1980482f01105c00e0ac0241380382301104401207c0440f00481d00903800e06c01c0c80481700902a00e04c0440900381100702001f5b803e2c80ab690156c201a9a404d2c807a4a00f48c02a8f804d1900596d0192d2016594064b080c9550090cc00e1940243200385502f0a802a0f801c1900c81e00702401f5ac03eb380ac6b00f8b601f14c04db5807b5b00f6b401ed58055a7009b4301368401e9ac03d35007a677e24cc01e93c05527007a4300f48401e8fc04d1f007a3d0192d603259c03caf80795b00f2ae01e54c054a780a94301327e0264cc03c9780792d00f2560324a403c9380c92500f24601e48401c3580386a0070ce05e19801c2f80385b0070ae00e13c0542700384300708400e0fc01c1980382700904c00e0940241200381f01903c00e06c01c0b80381300702401f5ac03eb380ac6b00f8b601f14c04db5807b5b00f6b401ed58055a7009b430136840129ac05d35004a670094cc00e96c0252b804a5300949e0129380252180aa4200947e0128cc03cb580796a00f2ce02e59803ca780a94e00f28601e50803c9f80993e00f27a00e4bc01c9700392d00725802e1ac05c3380785f00f0b601e15c03c2980a84f0150860260fc04c1980482f0090560120a40241380482301904201e07c03c0e80781b01103201e05c0640a80781300f02201f5ae0b2b3c1046b0158b601f14c04db5809b5b7e86b5034d59f09a7009b4378068401e9ae0613540a2677fc4cc02a93dfb127007a437004840268fdfa91f3f423d6ea2d603259c03cafb3115b0192ae01e54c064a7abf14301327e0264cc03c9780592d019256fc84a40649380592500f2466e448401c3599906a0090ce5d81980242f80385b0090ae00e14c0242795304e0070864581080241f80383300905e0120b401c15bf002a00705200e0a002413bef02600904a01209001c1180382100903e3bc07801c0d8048170070262000480573a80ad7500f6dc01ad9803daf007b5c0156ac03ad5003d31007a520154a0016574084ac8059550152a2f804e402c9aa1a1210090ba00e1640242a8038510070720120d405c0f07f0120070d0012190035ba00ae7e015ad2fb0df808dbe006b7600d6e801ed78035ab3eb2720234e002a94802cbe81097900b2ea0425c5ef09c8059354302420121f401c3c8048750070e200e0e40241a80b81e0fc0240471bc03636811c6b00f8d204719c03632811c6300f8c203e5bc02cb681096b0112d203e59c02cb28109630112c203e53c084a580f9470212860121bc0243680386b0070d201219c024328038630070c201213c01c2580484700708601207c05c0f00381b00902e00e04c3e8090048640450a801f5b803e2c80596d0112d2016594044b080486d7d00d400e1a401c3400b8660090ca01219001c3080b81e0f802401f5ac03eb3807c6b00f8d401f19df3a3301096b68e2ce01e57c03cad80795700f2a601e53c02ca680794b01129201e51c02ca280794300f28200e1accc03500486701b0cc01217c01c2d8048570070a601213c0242680384b00f09400e12401c2400484700f08c0121140242200384300708201207c06c0f00381b00902e00e04c3d809006d6b01dad401b59c036b3006c6b00d8ce03a9a803529006a4201d2d603a59c034af80595d00d2b601a564034ab80595500d2a6022544034a780694b00d28e01a50c01c3580e86a0090ce0361980242f80485d0070b600e1640242b8048550070a600e1440242780384b00908e00e10c0240f80d81e00703601205c01c0987a01201d6ac04697c0552f009a5b0234ae02694c0552900fa350192be04256c064ab81095300b26a0264bc0649581092901924e02648c0849080485f0070b601215c01c2980482f00705601209c01c1180481f01703c00e06c0240b8038130f202405e15003eb7007c5900d48c0225a4044b080c9557c60d402e19805c0f07801200fad602b59c035ab007a6b0154d402a99df113300aa350212d603259c03caf80a95b0152ae01e54c03c9780a92b02125202a49c03c9180a9210070d665c1a80243380d8660090be00e16c0242b80385300905e00e0ac0541500482701504c00e08c0240f80d81e00703601205c01c0987701200f2b8022560074aa007950 17 131071 7 127 11 2047 23 8388607
def cc_40_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ef497dc9781944d8a298418747f69ea5fe85f815dc75d815c845a0a4d344b083fed3333237f220516ae1506138613020dd50bc8090b08820802078206060018 0x2b5ac036b3806c5a8586d70a8daa149b3c2636600d6b601ad6a0d93500aa520212d6d3059c054af80695b00d2ae02a54c084a0c2513f00b27a0424ec0449cc2413700b26a0424cc0449880386b3380d401219c06c3300485f0070b601215c01c2980483f01b07c0120f40241e00383b0070720120dc0241a80383383e06400e0c401c1800481f01b03c00e06c0240b80381312602403b9e8036b6806c5a00f6f403add803db6811b6c00d69a03a9e80352900596d0252c20164f40849c80593500f26203a1e806c3b00486d0090d800e18401c3000483d0070720120d401c1880d81e1240240421300362d006b5a00f4bc01e94808d26811a3d0212820164f402c9a80b83e83806402e07848809009c5d8366a201ad2c075a1818a5d01d49e01e93803525809a4300f4840468fc04d1980595d01929e01a52c034a380e94301927e0424cc04c9780c92b01924e02648c0242780384b00908e00e10c0241f80b83e00706646c0c80241780382b00904e00e08c0240f80b81e00703601205c01c09890012011adc01b1b402e34806c6500b8c204ada4095b080895900d29401a5180949f0089320110dc0121b4024360038690090ca05618801c3080386001107c04a0c80440f00881201dad601b59c09635806c5b0258a60229ac02d33805a5f00d4b601a96802d2b806a560114a601693c09527008a430114840225ac044b50089678322cc01657c02caf00695b00d2b401a55c034ab00895300b2a402253c094a700894301128400e1ac0ac350048670110cc01217c01c2d8048570070a601213c044270038430250840120bc0441700382b00904e00e08c0441100481f01103c0120740240e00381b00703201205c0240a80381301102400e04401c0843456a01d8d601b19dfaa2ec2d36b83c6a201ad2e0e9a1c1a26a81a4840425ada58b380595d8302a2cf453c034a5806947021286b5c4fc0849980386b3360d401219cbc03300485d0090b800e14401c2800484f00709601211c01c2180483f2aa07c00e0cc8d01900481f1e203c00e06c0240b80381311a02401b9f8036b4806c790158e201ade4035ad006b5601569c02ad080353f007a7d0314f802a93803d21006a3e00d47a0165f4034bc8059750212e20164b5f989480592500f2420121f401c3c8048750070e202a1380542100482d00f05400e0a401c1400782600904a01209001c1080b81e11802504c100055ba41535c00f69802e1320902000483c0070600120d2099a600d86400907800e0c1fe92e41224c01549003e9100552000d8740170b801213001c1402482400fcf202b5a803e37006c6a00d8cc01f188055b500ab66013692026d040552ebfc25c82849c02a935fb92600aa4a00f49201e92007d2300aa4501f48802a90803d20807a4001d47c02a8f402ca681094900b28a04250402c9681292900b24a02a48405c2700484d00909800e12402422c1104200708200e1000241680a82a00705200e0a00541300482500904800e08405c0f08b0120070b403a1580242700384d01505c00e0880840f00381201d8b603b15c035ad806b570154b602a92c05521806a3b00d46603a56c064ab80c94f02129603251c084a180693f00d27601a4dc0349980a92f01524600e16c0742d00485701d0ac01213c0fc2700384b00908e00e10e0782100483f0070760120dc01c1980482f01505c00e08c0541100481f03f03c00e06c0240b80381311402401b1ac03633806c5d0156d602ad44035a5806b4300f4d601e9a803d3380ea6600f4bb03897003d1f807a3301d2d603259c034a780694b00d28e01a50c0549f80a93300f25e01e4ac03c938079230070d603a1a80243380e86600909e00e12c0242380384300907e02a0f801c1980a83200905e00e0ac03c1500482700f04c00e08c0240f81f81e00703601205c01c0988901200f8b601f14c03dad807b5a00f6ac02ad3804da1809b4200f4ca01e97c03d2f007a5d00f49e02a93803d21807a4200f47e0268f803d1e80795f00f2b601e55c03ca980a94f0152860264fc04c9980792f00b25a01e4ac0449480792700b24a01e48c03c9080485f0070b601215c01c2980484f01509c00e10c0542100483f0070660120bc0241680382b00f05400e0a401c1400482700f04c0120940241200382300704201207c05c0f00381b00902e00e04c06409007a6801d4780121d00bc3200b82400fcfc01f5a40563c80ac7100d6f2026da403dad007b5601569c026d0803d34807a6801549c01e90804d1f007a3d01d4780165f4064bc8059750192e203259403c9680c92901924a01e4840243ec0b07a0070f200e1e005c3b0048750090e800e1c40542700a84200905a01e0a801c14bf102800f04c01209405c1200382101703c032049fda3800ab648060f002e1d00241e0038307f68f10081e005c3a1190400070700120d001c2000483400fad201ed79fd9a6809a395822820164f40449c80593501126200e1048c02000483d80e07400e0e401c1c00b83600906a0120d001c1880b81e1100240329f0045380059740192c80561e00443a00481c0070200229e00653a00ca6400b2f801e59004c9e0158780110e821c08001c0c0048147f20980120f001c2000d8347f26d00129a0044b400c9640192a80121a005c3200c85400fadc01f166019b4c023610134d20269640752500ea467c647cf088c8064b68159690192ca056584064aa8048660070ca01219001c2a81785480207c00e0ca0000f003812 16 65535 6 63 11 2047 23 8388607
def cc_40_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9085c18d9fb22f9886e9cb7009a22cb23e45a71a3149e66490c2480118188a04440220040be84590c2b03104a878143c001d810a888442019120b82058082c0014040014 0xec6200d8b401ad88035ad006b560134720268c405c1f43f03201703c284048036b7006c5501d6d70f0da4075b180eb6187c6b201ad2c075a1809a6b00f4d202696404d21809a330192de0165b4074b58089690192ce016594074b180896101929e01a52c034a380e94301927eb0c4cc04c978099230090de0121b401c358038690090ce01219401c3180386100909e00e12c0242380384300907e02e0f801c1991e03200905e00e08c0240f80b81e00703601205c01c098a001200d8b4046d9403daf007b5201d69a01e8e403d1880593d0112720164d40449880483d0070720120d401c1880b81e13e02401f184035a5011a5500d47a0164b402c9280b81e13c02402b5ac036b3806c5a0236d70f0da808db3811b6600d69a0269ac08d3543b2660154bc02694c05529009a4101346601e8c5bc0b580c9670152be01a56c034ab80a95301927e0164f408c9d80893901926e0164d408c9980893101325e02648c01c3599f06a0090ce0361980242f80385b0090ae00e14c0241f80483d00707600e0e40241b80483500706600e0c40241780382300903e03607801c0d8048170070262740480243201785400fadc01f164055b480ab610134640165b4044b48059650112c203255402436c3906a0070d200e1a005c330048650090c800e1840541f00a83201703c03204803eb5806d670158d601b16c03e29806b5a01368401e9ac03d35007a678704cc01e93c05527007a4300f48401a8f4064b580c96700f2be01a56c034ab80795301529e02a50c03c9780592d00f2560224a403c9380592500f24601e48401c3599e06a0090ce05e1980242f80385b0090ae00e14c0242780a84e00708602a1080241780482d00705601e0a801c1480382800904e01e0980241280482400704600e0840240f80c81e00703601205c01c0980c81201dad601b59c09635806c5b0258a6026dac035ad809b530136860229ac04535005a670194cc01697c0352d806a5a00b4ae01a95804529805a4f01949c02290c04521005a3f01347c0228cc0451900896b0112d402259c064b300595f00b2bc01a55c044a980595201129e032538044a180894201127e0264f80449980793200d25e01a4b80349680386b02b0d401219c0443300485f0070b601215c01c2980484f01109c00e10c0942100483f0070660120bc0441700382b00705201209c01c118088220070422700800240f80481d00703600e0640240b80481500702600e044076b5806d6788e8d601b16e22229809b6b8866d5108d9a209af009b537e86a4026d0c03535c4026a01d4cf0f499808d27c3a24e00d486e5490804d1fc3723e7e847addc5ac064b380c95f00d2b601a55d850a980c94f5842860264fc04c9980692f00b25a0324ae1b09480c92700b24a01a48ce409080386b33a0d401219cbd03300485f0070b601215c01c2980484f2ae09c00e10c8e82100483f0070660120bc0241680382b00705201209c0241280382300704201207c7980f00381b00902e00e04c4d809006d6500d8b601b16a199b4806b5b01d6a603ad2c075a480eb438546820425a4074af80695b00d2ae03a54c074a780594d01d296022524074a380594501d2860225056d09f8109330090be00e16c0242b80385300909e02e1380242680484c00709600e1240242380484500708603a10801c2080384000907e02e0f801c1991c03200903e02e07801c0d8048170070262680480363500ec5a00d6d401ad980849c8109310170bc03a14805c1f43003201703c26404a191ba00eb5c0170990bc1000241e00383001b0b802e13005c2600483c860cf003edb2179b000d8740490d800e18005c2600483c866cf002b5e4076b6806c5a01f6da03edb2189b0c2a36000f6bc01ad68035ab007b520154a40165b4094b080593d0212720164d40849880486d0090d800e18401c3000b83e00907a0120f001c1c80483585c06400e0c401c1800b81e1300250a11d0075ae00b84c8460800120f001c184210640470980120f00362d42836500f6bc01ad68035ab007b5201d69a0164f40449c80593501126202e0f80241e80483c0070720120d61581900383100706002e0784b8094283680090f800e1c005c1e4220300090d90a15b803636806b4a00b2da0225a402cb28089610170dc0121b4024360038690090cb09c18801c3080386001703c258048085ae008b4c02129001651006c2601b8400070700120d0045a601095000b2780424c00242600384001b07806e0c04a80842106400907802e1b00253442125800d8b508cdaa111b3006b5a8384d402a948084a081b93d02127206e4d40849880386a8400cc00e1340842600483e00707a0120f00840f003812 17 131071 7 127 11 2047 23 8388607
def cc_40_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xbccfd7ed29f414f01a24acde6a405f1e048f0046c1a173f0b018246bf045c762df886f80b52556882a0284ec2a7601331081b040809d65cc74847b81a53070c4016e0001 0x36bec6c57c00fae201f5c234a3800ec5a8d06fb19cdf003db8807b708ca6cb18cd90075a680ea5a8c047517c8e002cbe81297100b27a0424e402c9a81093101f25a0121f401c3880483d0070720120d401c1880b81e16602404b16c09629812b4200b4becfc9780452d805a570114a602294802d27812a4e01148602290802d1e80895f00f2bc02256c034ad00895700d2ac02254c03ca900894f02529c02250c044a100593d0090be00e16c0242b80385300909e02213801c2181284200905e0220b801c1580382900904e00e08c0441100382116404001207c0240e80381b00703201205c0240a8038130070231ed1b63d230c6f3618dc697178d0e211253c823200b2db1745859f0a781094b62e28e04250d6f09f81093353825a0121b401c3080484f00709601211c01c2180483f01707c00e0cc9181900481f01703c00e06c0240b8038131620240121500363480ab590156a201a9280551900595d0112b2016554044a880485d8b60b400e16401c2c00b8560090aa01215001c2880a83e01506402e07858009006e7e00dad201b1fa2d23e006c5e00d6f202adc4055a4806a5a0154640165f4034bc8059750212e313c52402ca280487d0070f20121d401c3880384900908a02a0f80541900b81e15e02401f1ac03e34807c590316d7144da40c5b1818b6101569601ed0c075253c72320312de0165b4084b58089690312ce016594084b180896100f29e03a52c074a38079435ba27e0424cc0243780486d0070d600e1a4024338048650070c600e1840242780384b00908e00e10c0241f80b83e0070664880c80240f80b81e00703601205c01c098ae0120156e8062d7005c264560408a68b1158d6007daa00d8740170980120f003f3c80ad6e0158d514916003db7006b6a00d6cc01ed8a2b9acc5135801f6aa03ed500553501295900b2aa0164f40849c80593502126200e1640242a80b83e00907a0120f001c1c8048358aa06400e0c401c1800b81e15a02403619003eb480ac6500f6bc01ed480849c81093101707c00e0e62981900383100706002e07856009007d690156ca01ed78035ad006b5600f6a4062d3402c9e80893900b26a0224c40241e80383900906a00e0c405c0f0ab01200fad602b59e29235007c520156d7144da8055b380ab6600f6a601ed48084b5b5616700f2be02a56c054ab80795302128202a4fc02c9e80a93b01127202a4dc02c9a80a93301126200e1acd083500486701b0cc01217c01c2d8048570070a600e1049082000483f00907a00e0ec01c1c80483700906a00e0cc01c1880481f01b03c00e06c0240b8038131540240169f00453800c97c00d2f00165d0044b844e16415204001f580046b7005c6d00f8d201719403e30c4e4550256d204ad84095ac812a320112b204a4f80449900486d0070d201219401c3080883e02506402207804409007d6b89eace04b1ac0562d807c530256840229ac04535005a676a84cc01697c03d2f008a5b00b4ae01e94c03d29005a4f02549c02290c0452100896b0112d402259e268b300795f00f2bc02256c02cad00595700b2ac01e54c03ca900894f02529c02250c044a100386b02b0d401219c0443300485f0070b601215c01c2980484f01109c00e10c0942100482f01105c00e0ac01c1480482700704602208801c108a802000903e01207401c0d80381900902e01205401c0980381100fad716559e2c23343745e8a86d602ad6c03da9c503498824b4f0c8c8084b5b5316700f2be04256d898ab8079538982920165156d89f8109330070d66801a80243397b0660090be00e16c0242b8038530070920121140241f95803e0070664800c80240f8f401e00703601205c01c098a70120236e803ad70035a600b84c8920810fc9d22492600ea4801f48803a90006c3a00b85c00909802b9e4036b5007c6e00d8d401b19803e3100ab6e0156c4026d2404da080ea7587c4e912893807526c3c24c01d49401a9240352400fa4601d48a03e91007521006a4100d48002a8f80551e80594d021292016514084a080592d0252520164940749080b84e00909a01213001c2480484589008400e10401c2000482d00705201209401c1080b81e14c0240120f00362d00eb6a01d6cc03a9a807533006a5e00d4a40164f40449c80593501126203a1a806c3300d83e00907a0120f001c1c80483588c06400e0c401c1800d81e14a02401b5a803e3d00ec7600d8ba03ade8075bb006b6e00d6c401ed040353d00ea7600f48c01a91622922007a3e00d47a016534084a480594500f2820164b40949480592500d24203a1e806c3b00484d00709201211401c2080482d00705201209401c1080d81e14802401b16c07629809b6501369e046d38035a1809b420134be01e97804d2e806a570134aa02694c03d29009a4f0134860268ec03d1d00c95f00d2b601a55c064a980c94f01928601a4fc02c9e80993b01326e0164d40349980992f01325602649c04c9180485f0070b601215c01c2980484f01709c00e10c08c2100483f0070760120dc01c1980482f00705601209c01c1180481f01703c00e06c0240b80381301902401f184035a580eb4301d4da03a8fe1d91f006a3301d46403253c034a580694701d2860324fc0849980692f00b25a0324ac0649380592500d24601213c01c258048470070860120fc05c1f00383323e0640120bc01c1580482700704601207c05c0f00381b00902e00e04c51809006d6b00dace03b1980362f00ab6b00d6b601ad4c03535806a6700d48b0389100351f80aa3e00d46601a8c8074b580c96700d2be01a56c034ab80695301527e02a4cc0349780692b00d24e01a48c01c3580e86a0090ce03a1980242f80385b0090ae00e14c0241f80a83e00706602a0c80241780382b00904e00e08c0240f81f81e00703601205c01c098a201200d8b601b14c035a9809b4300d4ca01a95c0352b006a5500d49e04693803521806a4200d47e0268f80351e80695f00d2b601a55c034a980c94f0192860264fc04c9980692f00b25a01a4ac0449480692700b24a01a48c0349080485f0070b601215c01c2980484f01709c00e10c08c2100483f0070660120bc0241680382b00705201209c0241280382300704201207c05c0f00381b00902e00e04c0640900b84c 17 131071 7 127 11 2047 23 8388607
def cc_40_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xacf71afe1c637b053eea215420a8404e0a9b05225244048028f0508596aa1f383e006850d001a0027344c0870a0e0016182a0830906000b040e20007 0x258b604b14c04dad809b5302169c026d0c065a1005a5f0114b601695c04529805a4f0114860168fc04d1f005a3d00b46a0228cc0451900895f00f2bc02256c034ad00895700d2ac02254c03ca900894f01929c02250c044a100593501125e0224b80449680485f0070b601215c01c2980484f01109c00e10c0942100483f0070660120bc0441700382b00904e00e08c0441100481f00903a00e06c01c0c80481700902a00e04c01c08c8745b9088a6026d6e219ad41a3560136a6f90d3804da1bc93420314bf20c97804d2dc4025a0314af20095804d29c0c25202349f1fc93804d21bbf2420192becc856c064abb0c15301929eb1050c04c9fa9d13d48226a0264cc04c9780592d0192571f84a4064938059250132468084840242f80385b0090ae00e14c0242780b84e0070864ac1080241f80383300905e0120b401c1580382900904e01209401c1180382100903e02e07801c0d8048170070262f40480362d006b4d00b27a0224e402c9a80893100907a00e0e40241a80383101703c2f0048035adc7c35900d6a601ad44035a5806b4900d6871b0d04034af80595d00d2b6022564034ab80595500d2a601a544034a780694b00d29201a51c034a18109415c427e0424cc0242f80485d0070b600e1640242b8048550070a600e1440242780384b00709201211c01c2180384100907e02e0f801c1992a03200903e02e07801c0d8048170070262ec04803dad80ab5900f6a601ed4403da580ab4900f68601ed0403d2d007a4a01546401e57c03cad81095900f2ae01e54c03ca880794f00b29a01e52c044a480794700b28a01e50c03ca080a93f01526601217c01c2d8038590090ae00e14c01c2880484f00909a00e12c03c2500384900709001211c03c2300484500908800e10c01c2080483f01507c00e0cc0541900481f01703c00e06c0240b8038131740251ad1823c1b4007b6000d6a84a4102399aa47846c00d8c91dcd7003da612805024e0811d59e235228007b6c00d6b11c8d4007cb60109600090d800e1809302047335c00708001f1b239232011b748e26b801ad3008d1c01093801f26849414001c1c0048348d28a51e4d7c03daf47635b00d6b51d0d5c035ab47035300f6a403e57c084ad80f9570212a604250407c9f80593d0212760224e407c9b8059350212660224c40242f80385b0090ae00e14c01c2092404000907e0120f401c1d80383900906e0120d401c1980383100903e02e07801c0d8048170070262e4048036be806d7c00fae202b5c00762900ab7d0156f801adc4035b800eb4d00d4b401a8c80751800597d0252e20164f40849c80593501d26203e4b40243e80387100907a00e0e40241a80383101703c2e004803629006b568da6aa01ad340849c81093100707200e0c405c0f0b70128d68ba01b1680362b46a4558cc6ca01ad363111d01093902126200e0e401c1880b81e16c02401b18002cae80895900b2aa0225440242e8038590090aa00e14405c0f0b501200fce001f58233230007b6001d6991848e007c92007d6200fac001f144075a546426201d49403e4b405c0f0b401200fac001f5c231238007b708c26c801f18404d36809a5900b25a01649405c0f00c812 15 32767 6 63 11 2047 23 8388607
def cc_40_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2a158e0ec7016203a7d2d36128c1f2ab794424a2024c0b171e8a42c441e22010e857bd73d01dd722ca4362852b0c9188075ad3a019ca0cb85a3ebb1ec10d04c2e74002e 0xdad601b59c03635806c6700f6d601eda803db380eb6601d4d603a99c0352f806a5b00d4ae01a94c03527806a4b00d48e01a90c03d1f807a3b00f46e01e8cc074b580e96700d2be01a56c034ab80695300d29e01a52c034a380694300f27e01e4ec03c9b80793354025ea104ad2e893a201230070d603a1a80243380d8660090be00e16c0242b80385300909e00e12c0242380384300907e00e0ec0241b80383300905e00e0ac0241380382300903e03607801c0d80481700702633c04804db84613649384c801f5c00763849c36400fad401f1ea4ea3b007c5d0236f5180dd803db7007b6200f69c01ed3003da1007b4100f6800469ea4d93b007a3e00f47a01e536488a480c94500f2820164b4094948059250232426941e806c3b00484d00709201211401c2080482d00705201209401c1080d81e19c024026dc007d3e006a780134e00275b803e34807c6100f4d202696402cb680896900b2ca022584024368038690090ca00e18405c0f00c81200fad726559c04db5809b6a8be6cc01ed7803da9807b520134d60269a804d33c9826600f47e01e8f803d1e80c96b0192ce01e57c064ad80c95700f2a60264fc04c9980992f00b25a0264ac0449480992700b24a02648c0449080386b3480d401219c06c3300485f0070b601215c01c2980483f0070660120bc0241680382b00705201209c0241280382300704201207c0640f00381b00902e00e04c064094954740136900120f001c18009b7892a6d00469c00241e00383000fad52591e803635007b7a9286ec01ed7403da6809b4c90c4f401e98803d19007a3000b29a04a50403c9e81093991426a01e4c4d183d00d87600909a01213001c2080384000907a00e0e40241a80383101b03c33004802d3e008a7000b2e924059065810008a3800b46802653002c9e00f93401126032808002ebe007d7001d8e0016dd2481b2007d6a00f8f52491d803e2e807b4d922692042d1403da0812a7a6be4ec01e9b803d31007a4e00b49a01e93002d22807a4200f48201e9000951d2582360252f523c5d802cb300594600b28a01651008c9f01193200f25c01e4b40ec3d00d87600909a00e1240242280384101b05c00e0a40941100382119204001207401c0c8048150070220169f00453800f97c00d2f00165d0044b80c8020011adc0171b403e34805c6500f8c20269a404d308079690112b20224a807c9300486d0070d201219401c3080881e01102401f5ae46ab3810b6b0216ce01ed7c085ad810b5700f6a60229ac04535005a676bc4cc01697c03d2f005a5700f4a601e94802d1f808a3b0114740168dc0851b008a330112d60225a8044b3c8c16600b2ae0165580449f80993e0112760224dc0449980893200f25e01e4b803c9680386b02b0d401219c0443300485f0070b601215c01c2980483f0070760120dc01c1980482f01105c00e0ac01c1480482700704602208801c108c702000903e01207401c0d80381900902e01205401c0980381100b698046d0008d1800594c02528001213001c2000483c00706031804003eb500fc7a00b8ec01b1a803dbd00fb7600f6ba016d3803da6808b4c00b49204690403d1e80ca3991446a01e8c407cbd00597600b2dc01e58802ca700594d00b27c0164f402c9e00593900f2640164c403c9828312a00b24c03e1e806c3b00584e00909a01213001c2480484500b08400e10401c2000483d0070720120d401c1880581e00703201604801c088c501000fad72b959e4f22d007b6b95a6d52b0d9e4f9b349e34d9084d717899c03d2fc4425b83a4ae01e94c03d1fc9a23b92e47324c8dc03d19b802316f22d6d7459c03cafb3415b6322ae01e54c03c9f80593d91c27722c4e64489b80593500f266aa84c54f097a8112b4ae24e86c48c01c359a206a0090ce0361980242f80385b0090ae00e14c0241f80483d00707600e0e40241b80483500706600e0c40241780382b00904e00e08c0240f80d81e00703601205c01c098c401201dac403b174035b5006b6600d69c026d24035a1009b4101368001e9b803535006a6600f4c401a93807526806a4c01549402692404d2400aa4602348a02a91003521009a4100d480016534084a480594501d28203e4f407c9a80592d02525201649408c9080484d00709201211401c2080482d00705201209401c1080b81e186024026d3003d1e007a3001369801213001c2000ed6a01d8ba03ada8075b3011b4a013692026d22431a3009b4100f4dc01a9a803533007a6200f49c04693403d26011a4a01349202692242923011a4503148801e90804d20807a4000b29a04252402ca281094101f27a03e4d402c9681292900b24a0464840242680384900908a00e1040241680382900904a00e08405c0f0c201200f8be01f17803e2e807b5b00f6a601ed2c055a4807b4300f68201e96c03d2d009a5900f4ac01e94c03d28807a4601547c0268cc0551900795f00f2b601e55c03ca980794f00b29a01e52c044a480794700b28a01e50c03ca080a93f0152660264bc04c9180485f0070b601215c01c2980484f00909a00e12c01c2480484700908a00e10c01c2080483f01507c00e0cc0541900482f00704601207c05c0f00381b00902e00e04c6080901f84c00907801b168035ad006b4d0134720268c402c9e80893900b26a0224c405c1f00483d00907800e0e40241ac8203200706200e0c005c0f0c001200d8be01b1780362e806b5b00d6b201ad4e409a8806b4b00d68601a92c03524806a430134820268cc034af80595d00d2b601a564034ab80595500d2a6022544034a780694b00d28e01a50c0649fac513301325e02648c0242f80685e0090ba01217001c2d8038590090ae01215401c298068520070a200e1400242780384b00908e00e10c0241f80b83e0070664b00c80241780382300903e02e07801c0d8048170070262fc04808daf807b5e0236b601ad6808dab806b560236a601ed4804da6809a5b0134a6026904064afb3315b0192aec3454c0649f80593d0232760224e40649b8059350232660224c404c978099230090be00e16c0242b80385300907e0120f401c1d80383900906e0120d401c1980383100905e00e08c0240f80b81e00703601205c01c098be012 17 131071 7 127 11 2047 23 8388607
def cc_40_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xac1e4e4fa6d0b368099c34cc06512b093f771b354c9a804c897561ca8a4d097864412ace8ead855402982148089e0c4e022289114008a00430421800ec406e1034060034 0x986ad32e116807daf80fb5e01f6b7304d6807dab80fb5601f6a7300d4a2a92fc4825b85c4af04494c07d1f81ba3d01f47603e8e407d1b80fa3501f4672fc8c407caf80f95b01f2ae03e54c07c9f80f93d01f27603e4e407c9b80f93501f26603e4c407c9780f92b01f24e03e48c01c3280d8640070be00e16c01c2b80385300709a02e13001c1f80483e00707a0120f001c1780382b00704e00e08c01c0f80f81e00703600e05c01c098038129b6ad32dd16807dafcda35e9b06b72d8d6807dabcd73569aa6a72b4d4a2a12fc4725b85a4af04094e6691f80fa3b99847203e8de62919bbf23101f2becd456c07cabb0e15301f27e0164f407c9dcc413901f26e0164d407c99ab513101f25ea2c4ac07c93a2a1230090be00e16c0242b80385300907e02e0f80241e80483c00707600e0e40241b8048350070672f80c801c1880383000905e00e0ac0241380382300903e02e07801c0d80481700702636004808dba00ab6c00d6c801ad70055aa4bb2740154d801a9900352e00aa5497208002a910056b480ac650156bc03ed74075aa80ab5201569403e8e65c91880f93d01f26a00e19406c3200385d0070aa00e13401c2280483e00707a03e07801c0900ad690158ca02ad7c03daf00fb5d00d6ae03ad54055a9807b5201569601ed280552f806a5b00d4ae02a94c0352780aa4b01548e01a90e5e11f80fa3b01f46f2e88cc054af80695b00d2ae02a54c034a780a94b01528e01a50c07c9f80f93b01f26e03e4cc07c97a8a12b01f24e8a448c0242f80385b0090ae00e14c0242780384b00908e00e10c0241f80b83e0070760120dc01c19cb803200905e00e0ac0241380382300903e02e07801c0d80481700702635c048036b4806b6500d6ae01ad58035aa806b4d00d4be01a96c0352b806a5300d47e01a8ec04d1c806a3700d46601a8c4034af80695b00d2ae01a54c0349f80593d00d2760224e40349b80593500d26601a4c407c97a8912b01f24e89c48c0242f80385b0090ae00e14c0241f80483d00707600e0e40241b80483500706600e0c40241780382b00904e00e08c0240f80b81e00703601205c01c098d601200dadc01b1540553780aa6b0134d202a99c05531809a6101549e01a92c0352380aa430152de0165b4054b58089690152ce016594054b180896101529e01a52c034a380a94301f25ea204ac07c93a261230090de0121b401c358038690090ce01219401c3180386100909e00e12c0242380384300905e00e0ac0241380382300903e02e07801c0d80481700702635404802432017854013adc01b1b40363280ac5900d4d202696403525006a4600b2da0225a402cb28089610192aa0121b65a0350038690070d002e198024328048640070c202e0780640900ad6b00dace026dac035ad806b5a00d6ac0269ac04d35009a679664cc01a8fc0351f006a3d0192d603259c054af80695b00d2ae02a54c04c9f80993301325e0164b404c9580892901324e01649404c918089210070d669c1a80243380d8660090be00e16c0242b80385300907e00e0cc0241780482d0070560260a801c1480382800904e0260980241280482400704600e0840240f80c81e00703601205c01c0980c812011adc01b1b402e34806c6500b8c202b16404d34809a610214aa01a5a4044ac80694a00d28c0121b401c348048650070c20220780440900ad6b00dace042dac085b380ab5f00d6b601ad5c055a9808a6b00b4ce01697c0352d806a5a00b4ae01a95802d1f808a3b00b46e0228cc044b580896a0112cf2c459802caf80595e01127e0264f80449d8089370112660224c80349780692e00d25a00e1ac0ac350048670110cc01217c01c2d8048570070a60120fc01c1d8048370070660120bc0441700382b00904e00e08c0441100481f00903a00e06c01c0c80481700902a00e04c01c0880ad6b00dacf2dd1aa4f229006b6b96c6d402ad9e5a9b349e34d90e4d71b899c0552f806a5b00d4ae02a94c0351f80aa3b96447202a8dc03519b952316f42d6d9459c054af80695b00d2ae02a54c0349f80593d0152772c04e40549b80593500d266ab44c550897a8712b4bc24e89448c01c359a606a0090ce0361980242f80385b0090ae00e14c0241f80483d00707600e0e40241b80483500706600e0c40241780382b00904e00e08c0240f80d81e00703601205c01c098d401200dcfc01b5a40362d006b7e00f6fa03edf0035a6806a790234e32648e403d1880597d00d2f20165d4094b880593d91a2720164d403c9880487d0070f20121d401c3880483d0070720120d401c1880b81e1a602401f16803db2807b5f00f6bc01ed7403da6807a5f00f4b601e95c03d29807a3f00f4760268e403d1b807a3300f46201e57c03cad80795700f2a601e4fc02c9e80793b01127201e4dc02c9a80793300f26203e4bd4309580f92744624601217c01c2d8048570070a60120fc0241e80383b0070720120dc0241a8038330070620120bc01c1580482700704601207c05c0f00381b00902e00e04c69009007e7e00fad201f16803db4807b6800f69a03ad3008d3c811a718ca4ca01e8f64e91cc9423500f4620165f4094bc8059750252e201e4f64909c80f93500f2620121f401c3c8048750070e20120f401c1c80483500706202e07868809009e7c9544f1298992551be009b709384c929498004f3e49557c01d8f803adc25213000f97c9502e00121f001c384a626c94a2c0026de2521ba46436400f4c928c4a007c9200382800904803e9f0045380059749202c80229e007d3a00597c00fadc01f164075a54ab26f9524d60269a653933ca22630134c318c95403d2780ea4b01d48e01e90c07cb780596d9422d60225a407cb38059659402c602258403ca780e94b01d28e01e50c07c97a8512b01f24e88448c0243780486d0070d600e1a4024338048650070c600e1840242780384b00908e00e10c0241780382b00904e00e08c0240f80b81e00703601205c01c098d0012 17 131071 7 127 11 2047 23 8388607
def cc_40_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe1756b0e75811b3f7f9c3de3dc25ac53860052a6b54e0aa4855200a821d4100a0804c87a2480df666d0536801a420cc0c65812fc6128ac5a742491104405658162a0016 0x373f006d6900d8f338d1c4085be806b7900d6eb388dc402d3e806a7a00d4f201a9e00353b005a7500d4e801a9680352b2e824e590484a8c8f91911900597e00b2fa0165f002caf4e014e58e28537c4f91689900692e00d25a0121f401c3c8048750070e202e1389702100b82e00705238008801c108dd02000903a00e0640240a80381100d8b604b14c085af806b5b00d6ae042d4c085a7810b4300b4be01a96c0352d005a5700d4ac01693c09527008a430114840168fc0851f008a3b00b46e0228cc0451900595f00b2bc02253c094a70089430112840224fc04c9f00893b01126e0224cc0449900692f00d25c01a4b40242f80385b0090ae00e14c0242780884e00708604a1080241f80383b00906e00e0cc0241780882e00705600e0a40241380382301104400e0846e01000481f00903a00e06c01c0c80481700902a00e04c01c08d0656ea0c8b201adae5b1b4d033639ec6c201ad2e571a1cf026f00d4d71009a403533cea2639d24c316493c03525806a4782c486fa88fde5119ce416f00b2da01a5ad940b480696700b2cb37858e6e8b0b4314f00d29601a51d878a1ae713f58c266a884bd46895a5f1274582460121bc0243680386b0070d201219c024328038630070c201213c01c258048470070860120fc05c1f00383325a0640120bc01c1580482700704601207c05c0f00381b00902e00e04c6d80900ac6a0158b401edbc055b680ab6b00d6d402ad9c035b300fb650156b601ad6803d3780aa6b0154ce01e98c03d2f80aa5b0154ae01e94e6a11f80fa3b01f46f32c8cc03cb780a96b0152ce01e58c03caf80a95b0152ae01e54c07c9f80f93b01f26e03e4cc07c97a8c12b01f24e8ac48c0243780386b0090ce00e18c0242f80385b0090ae00e14c0241f80b83e0070760120dc01c19cc303200905e00e0ac0241380382300903e02e07801c0d80481700702636804803e2f807c5e00f8ba01ed6803d2f807a5b00f4ae01e94c03d27807a4b01349201e91c03d21807a4100f2be01e56c03cab80795300f29e01653403ca580894900f28e01651403ca180794101f25e03e4ac07c9380f9230090be00e16c0242b80385300909e01213401c2580784a00709200e1200242380784600908a01211001c2180384100905e00e0ac0241380382300903e02e07801c0d80481700702603e048056b480fc5d00d8ac03b15407d24cca24101f29203e50405c2700384901f08400e1066102000b81e01f02402b9e40563700fc6d01f8d801b19807632806c640158c402add4055ba00eb6601d6ca03ad766c9ae00ab4e01569a01ed326992680fa4901f48b32490408d1c80ea3101f29a03e52407ca280f94100b27a03e4e402c9a80e93101709c01213405c2600384900908a03e10801c20cc104000907a00e0e40241a80383101703c03e04803634806c5f00d8bc01b1740352f806a5b00d4b201a95c03529809a5100d49e01a92c03523806a4300d2be016574034ad80695900d2ae016554034a980895100d29e01a52c034a380694301f25e03e4ac07c9380f9230090be01a1780242e80485c0070b600e1640242b8048550070a601a14801c2880385000909e00e12c0242380384300905e00e0ac0241380382300903e02e07801c0d80481700702603e0480562d007b5e0156ba03ed566911e80fa3501707c03e0c805c0f00f812015ad401f1b805636807c6c0158d402b19807e3280fc640156eb358dd0055b700ab6d0156ba03ad70075a700ab4d00d69934493407d2480fa459904820468e40551880f94d01f29203e51407ca080593d01f2720164d40549880b84e00909a02e13001c2480484501f08400e1066002000483d0070720120d401c1880b81e01f02401edf0075ba007b6c01d6c9340d7005636006c6400d69002ad1008d1c007b6c00f8d803b19267a2e4d237400f69003ad1008d1c4d056901f8bd33d148035ad006b5601f49403e52407ca080b84e00709203e10801c2081b84001703c03e04a6a33ccbc56a01f8dd34d1a807e334d14620236e802adb8075b34ce35c01f69c026d3007d2500fa4801f29a03e52407ca280f94101f2720164d405c2700484d01709800e1240242280f84200708206e10001c1c80483501703c03e04804dad809b530134be01e97804d2d806a5a0134ae01a95804d29807a5201347e0268f804d1e80c95f0192b603255c064a980993f0132660264bc02c9680992b01125202649c02c9280992301124201217c01c2d8048570070a60120fc01c1980482f00905a00e0ac04c1500382900705001209c04c1300482500904800e08c01c1080481f01703c00e06c0240b80381301902401e9f00753a007a6c01d4c80629726522e009b4898e4e802a9b003532007a4801548801a90004da4007a6c01d4c801a92007522007a4000f6d801f5a403eb0cbb45a98e6b403ed5807d1d009a3901f46c02e0f807c1900b81e01f02532d9e65d2b500fc6e9928d403f19a6423100fb4a013692026d2007da300fb440234eb3189d00553700ea6a01d4cc02a98808d2e818a5c01f47c03e8f4064a680f94901928a03e50402c9680f92900b24a03e48405c2700484d01709800e1240242280f8420070832fc1000241680382900904a00e08405c0f00f8120216be042d6c085ab810b5300b4be02296c02d2b808a5300b47e0228ec02d1b808a330112be01e578044ad80695a0112ae01a558044a980795201127e0264f80449d8089370112660224c80449780892e01125a01217c01c2d8048570070a60120fc01c1d8048370070660120bc0441700382b00705201209c01c118088220070423640800240f80481d00703602206801c0c80381800902e0220580240a80481400702600e0440563500ac5a0156da02ada8055b300fb650156b400e1b401c3280385d0070aa00e13405c2600483e00707a03e07801c0900ac590070aa00e13401c2280383d00706a03e07801c0900ad690156ca03ad58075aa80eb4d9846980468e40751880593d01f2720164d4074988038650070ba00e15401c2680383d00707200e0d401c1880f81e00702402b168055b280ab5e0156ba02ad3408d1c80aa3100b27a03e4e402c9a80a9310070ca00e17401c2a80384d00707a00e0e401c1a80383101f03c00e04a5ca2d011a650154bc03a9680752b00aa5202349a03e8f807d1e80592d01f25201649407c9080386500709a00e0f401c1a80382d00704a00e08407c0f003812 17 131071 7 127 11 2047 23 8388607
def cc_40_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xac135802b005582aa834b2a8a34fc6846f0802062c0c07f0af71db2f34c66902cf0d903b1434c5a59fcb20140928004a183190447039407000a10005 0x6c50013698f549427d91800f94c9fe2804e4140024260038409fa4793f04c09c020009b489f668802a9d0055364ee25c9f425003e4909b828003828009048b2c94007d26008a4000d2a00165109b028008a4801f48802a5b2708ae00594c26a0a002b5a40362d006b4d0154be01a96c0352b80aa537a84834088fe8011d809a399fc46f3e48cc04d1880a95f00d2b601a55c054a9aca14101f27e0164f67c09d80893901f26e0164d67b89980893101f25ea404ac07c93a381230090be00e16c0242b8038530070824d01000241f80483d00707600e0e40241b80483500706600e0c40241780382b00904e00e08c0240f80b81e00703601205c01c098e50129e68f0026de1e99204f52382660813cd1c004db800ab6400f6b801ad527413e008a7038a2f801a5e002cba00897089c2c801b9f804f3e006d7e00d8d201b164035bccf43719e46d201a9e80353c006a4a7a446539c5f4034bc8069750212e33c45a402cb2a371210090fa00e1e40243a8038710070d201219405c1f13203200704202e078720093d13500136913b89709882800382800904800e1027723800483c0070600329f00453800c97c00d2f00165d00240e00381000d6f001add002412006e7e00dad201b1e677a38806b7a00d6f201ade0035bb006b7400d6b401ad59f59a73d03429da49cf2c9080351f006a3d0192fa01a5e4034bace217151e2728d84c402c96cec12900b24a8b44840243e8038790090ea00e1c405c2713004200707200e0c402416ceb02a00705200e0a005c1300482500904800e08405c0f0e301200d8b604714c035ad806b5a00d6ac046d3804da1809b4201349e04693804d21809a4200d47e01a8f80351e80c95f00d2b601a55c064a980c94f0192860264fc0649c8099330132620264bc02c9680992b01125202649c02c9280992301124201217c01c2d8048570070a601213c05c270038430230840120fc01c1c8038330070620120bc0241680382b01305400e0a401c1400482701304c0120940241200382300704201207c05c0f00381b00902e00e04c06409005e7c38ace93989e2740b400596446a24000e1e00243a0e20109cc6f8026dc0e293e006a780114e0ce89900373f005e7d011cf801b5f803634806c5900d6f203edc407db4805b619ce4fa01a9e40353a80ca719ca4d2016984034bd00597900d2f00165d802cba80597400b2e201659802cb280694a00b28c0164f807c9900592e4682440121f401c3c8048750070e20121b402c350038690070d0016198024328048640070c202e0f807c1900581e00703201604801c088e10105924a002292002d224e115c00b2984bc1406f8102332400114700168d004ca600593c01f2680224c001c1c0048341bc0413851c002db8010b7c0136e003e9f00353c005a70 15 32767 6 63 11 2047 23 8388607
def cc_40_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x94b27a355c3c3bc11ac21982180306a30484040101850003 0x1f14803da6807a5f0154b602a95c03d2980aa3f0154760268e40551b80aa3301346201e57c054ad80a95700f2a602a4fc02c9e80a93b01127202a4dc02c9a80a93301126203e4bd4989580f92747a24601217c01c2d8048570070a60120fc0241e80383b0070720120dc0241a8038330070620120bc01c1580482700704601207c05c0f00381b00902e00e04c7480900ac5b00f8a601ed7803da9807b5201368602693c08d27009a4301348401e8fc03d1f007a3d00f2be03256c064ab80795301929e03250c04c9f80993301325e0164b404c9580892901324e01649404c918089210090be00e16c0242b80385300909e02e13801c2181184200907e00e0cc0241780482d00705600e0a40241380482500704600e0840240f80b81e00703601205c01c0980c8120158b601f14c03daf80eb5b01d6ae01ed4c085a7810b4300b4be01e97802d2b807a5300f4a401693c04521805a3f0114760168dc0451980595700b2ac02253c094a70089430112840224fc04c9f00893b01126e0224cc0449900792f00f25c01e4b40242f80385b0090ae00e14c0242780884e00708604a1080241f80383b00906e00e0cc0241780882e00705601209c01c1180882200903e01207401c0d80381900902e01205401c09803811a0cacb4191966d9b480ab5b00f6a602ad2e851a4807b4395a68201e97c0752d80ea5700f4a601e93c07525d0924901d48e01e90e06120bed23f7b246601e57c074ad80e95700f2a601e53c02ca680e94ba1029203a51c02ca2807943604282ba84fd66899aa612f52425699049d1d89180485f0070b601215c01c2980484f00909a00e12c01c2480484700908a00e10c01c2080483f01707c00e0cc9f01900482f00705601209c01c1180481f01703c00e06c0240b8038131d002401adac035b4806b630156c201ad6c035a9807b4b00f68601a9bc03535806a6700d4c601a97c0352d806a5700d4a601e93c03d25807a4700f48602a8fc0551980696f00d2d601a59c034b180695f00d2b601a55c034a980794f00f29601e51c03ca180a93f015266a944bd48895a631274742460121bc01c358048670070c601217c01c2d8048570070a601213c01c258048470070860120fc0541f0038330150640120bc01c1580482700704601207c05c0f00381b00902e00e04c738094f537c0136e003e9f00453800597400dcfc02b9f0036b4806c7a00d8f001b168035a6cf427d00d4f201a9d677938bd8241a0a472f2c8c407cbe80697900d2eb38c5c5660a080593da082720164d56389880487d0070f20121d401c3880384127a0800120f401c1c80483500706202e078730094f335c0136994049209e0284fd2347ae6a1404d3004da0006a502760a0f589027e11813a040 16 65535 7 127 11 2047 23 8388607
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_40_40 (Nat.sub p 1280)) (cc_40_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_40_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_40_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_40_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_40_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_40_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_40_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_40_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_40_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_40_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_40_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_40_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_40_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_40_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_40_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_40_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_40_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_40_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_40_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_40_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_40_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_40_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_40_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_40_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_40_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_40_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_40_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_40_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_40_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_40_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_40_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_40_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_40_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_40_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_40_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_40_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_40_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0x284349a109268414900316e6ec59a088e6821399bad8e7ba3fa02d327ba3b9fe5027ba379f88f27e1309f4d127d1289ee8ce7b93b9ee4ce6eb619ea8e278b719e71c278b699e25a66ea6f9d71c6774709d693a759299d60aa6ea639ba986741689ca9f67337c9ca9a66e96f9bf1c66fb719c31c26f94e9be4fa6e9639ba58400c5797d5a65f35e9b2d725f35b97cd5a6b37497cd4e6767999d1aa6937499d18a67d6999f14a6735c97c8fe5f23998d9e66545c98d1aa6346298ed6a6327497c8ce5f13997f5a66134c97ed6a5fb5297e8c65f032002d6e5c23f9769d25c2339728c65c0329611aa5836a960d9a5a06a96699a5823996259a58139002d2e44d67912daa44b679409be5537c9409ae5417094099e52a6c94a58251b749464a2502639405ae50163912d9a44b4d9371da4e3649369da44a3b93159e4c2669128e64a47a92ada24a3769128de47c7691ed264836491e5da4493b91959e461669124e6452359124dc00b438fd16e42b4690a91a3f4538fc97a41032902d463f2568fc93a3f12900296e3e3598bb1b62ec618e0d7e3bc6c8eed723835b8eb9e2383578e6d7238c648e2d72383538bad862eb4b8dad562fd7c8d5176354558bf1c22fb7d8bedf2334608bed96322628bed9230c708c2d922fa3a8be8e22eb438ba58400a578b616a2d47c89959e264668aad662b3588aa0ca2636b8a60ca28c6a8a2daa2634989b59e2745589a59a2614900293e2424e8929322404286d1ae2303288a9121b45386cdaa1b36686cd7a1b26a87e0ca1f35986c99a1db6a87699a1b24e8721aa1c26686c8fa1b12900292e0c56a85d9e21937485cd8617e7885ed8217032830dae0fb6b8560ca0fb6a83ed9e13d6e84e18a0fb6683e4fe0f937840daa103668429621006683e0ca0c351830d0e0e032836d460c26a83259a0c15100291df7d6782ad7208a4e826d320924c822109f7c6b81e10a0725c7ded59f7a6a8161e9f7a677fedadffb6380e0e9ffb617fe5adff963800da6003618000fa0001e7fe1a9f7a667fa0c9fbc6a7f0d35fcb4c7f2131fc0327eeda9f7a4e7de8f9f7a3d7e759df79297e2999f782a7de09800a437b95adf5b7e7d69c9ee5677b8d99f406a7cf199ee35e7b8d59ee26a7c61a9f12667b8949eed6b7be5f1eed677ba599ee1390028fded2556f95ade5c727aad29eb1407aad19e5c707a6dc1e5b7e7a31c1e5b727969f9e5a7d7969f1e61287969c9be5676f8da9be366789199e2c6a78a109e22456f8d79e106a782d99be3526f89a9dc57d77b1c1dc5657731d1dcc64772911dc35e6f899dd246f76b5f1d246b7665c1d24677611b1d816075b5d1d6b4875a521d246374f179d3c5274ed89d3a6e74e989d24557485add21636f8999d14707379d9cdd76736dd9ce57c739591ce4647369d9be25f7331b9cbd6672f199be25e6f8969c4e7a7269f1c4e767135e9c84707135d9c7568712dd9c5d68717191c4a76712189be25770e901be25670a1a9c0a66706169c0a647024a1be2526fb5adbf4706fb59dbe1290028cdb5c5b6d714dbc35e6d6d6dbb35e6d6d4dba36e6d6d0db595e6d6559b725b6de971b72536d6539b593e6d60480095b6d2d65a346d68d185a336168cd2daf57c6bd1c1af37d6bcdf1b04706bc4e9af13868cd0da32616b6d65aa47c6a8dc5abc706aedc1aa3496a89c1aa14868c93da93496995c1a637169b1c1a6b7c69adc1a635168c91da3d7d6915f1a447c68ed79a323f00255da247c66f59d9bc6666ed259fc7c67e5c19ba6766e95d9cd67672d999d4556729999ba4966e8fc0094f63b1ad8ec53666d798eb6b63ad4d9817c65add99726a65a4d18eb4363a9a98ea6663a9798e96a64ad659327464a8cd8e966642da990a6b6425998e94e63a4f98f16663a4b80094b6235a988b51622d0d8c57062299d8b2666229458a46c62293d88a3f6225a8009475d959d7646b61ad797636b6164d17635b6125f18337660e9a9831345d8d0d8215c5d89597616a5d859d7bb6b5eed8d7bb615ee9ad7ba635f11c17c27c5f09d17c2645ee8cd761665e31a97a34d5e2da97925c5e29ad7614e5df59d7613e5d84b97612d00250d67d6b5d0df97417259f59d67b665cb19967b5e59ed596fd7d5c15f17047c5bed7967a675b95d96e37659e97d6c67a5b35a16c37659e95d69d6b5aa9f169d675a699967a3959e5a96816659e5480093f5515ad63c7259692963c705931c163a7258e5c95456758ad995436b586dd95435b5831c160376550d4d5e56b57adf15e567550d055426a5509995425e56e999542525505a95a27c56092d58a7c562991582435505995415e55056954156556599541525504f9540120024cd4ad6b5475a551a7e5465c94ad6752b16d4fc5d53e9194ac5352ada94ab6652a9994d46652a9794c35152a9594aa4e52a5080092f5271653356b51d5a54747151cdc94717e4cd59d466794cd1ad4457a5111e9444764cd16d4147a5051d94145d504919411464cd14d3ed6b4fd1c13f37c4fb59d333424cc9a93c34b4f2df13c3434cc9993ab4b4ead0d331664e61a9394664cc579383514cc5593656b4db1c1365674cc53933d6b4cf59d344554ce5993312e0024ad1fd6b4c15a5303724c35a53037047f59d1fc5b4b11752c34a4b51692d2414b0d212c14a47f14d2b56947eda92a24e47ed692926647ed492745a49e5292745247ed092245b4971652245748892d23a3d48e4a9222434880b92202247ed012134047e9a92034047e5a8009274791651e1553535ad16d6947251116c7145adf916b7246a9f116a7e466dc116a7245a5f91697d45eda51697c45a5c8d4d674579e4d4c6b44d5e91414444d1e91347635316d121444391e91117c4391d90e45d4385190ec5a43ada90e14435314d0c56b4325f10c567352d390956b4271c109b7c4265f109567352d090756b41e5f1075673529390256b4151c10517c40959d02c5b40cdb10316c40b15d02340352908d496a3fd5f5004583fd5c4ff56535259ce946f3f75f0e946b3f2dc0e94673ed1b0fb3603e95d0fa3483a518cf645e3d9148f63613d89b8f62623d85b8f61623a5154e936b3a4d8ce93613cf188e93593c91a0f23683a4d2cefc703bedf0efb743bed90e93433bb154e923e3b6d80ed4553a48c8ec4553a44f8eb3603a7154ea3453a68c0e9132352598e657a3995d8e6d7c39b190e617635257ce5466352578d495a3819e8e2c7038a5f0e06763855a0e14703805d8e015e35255cdf351352558dd166374590dd14c352548dc4583635acdb37036359cd8c5a365168d934d362da8d494e3555acd6c7035a5f0d5567357154d51663525080092334e8e4beb4b3468ecd1a393468dcbeb43342d24bea4f33c938cf23e2fa92cce3512fa91ccd24e2fa90ccbb5e32e948bea3f32a914c735e31cd48c725f31c978c725731e990c72522fa8ccc62492fa53cbe94b312944be9472fa50cbe93f2fa4ccbe92f306578be92b300d48c03402fa49cbf15e2fa48c0085a2b44fcad13b2f3180ad1372ee5b0ad1332b4144b9b6c2e6180ad03f2b40ecb84602b40dcb71602b40ccb596c2d6180ad01f2b406cb3a602ce8c0ad0172b6580ae35f2b8d6cb12602b8d5cb02502bb190aeb5c2ba8e0ae3532b6150ad013002158a014f28052cab25c28051caa13428050ca924428013ca004b29e970a004728010ca594a296518a00292924d0a001f28e4e0a001b284900a12382868c0a103828005ca00130020f87b45b25cd889aa3f26a8ec9d14026a8dc9c12826a8cc9a93b26a4cc97360266dc09726f2631c09726325f1c0971631ed15c962561ec96c9246d24ad3c92b4b24f5a092b4724ad0c923601ec95c90c66242d207b24f23cd988f2661ec92c8dd6a2369a87b247230d888c36022e9987b24322a5307b15b2271b47b1571ec53c87a6621e5987b14b1ec51c859662165307b1431ec4bc81d6b20f1c081d67206998819662065587b12b200d68803401ec49c7bd6b1f91c07e17c1ef59c7d3601f31547b9661ee5587b1230020c875a4f1d692c7905c1d691c780241d690c7594b1d650c7592b1d648c0081e1d2d240145b1b91646e3631b8d846e26f1b898c7116d1b85b86e1631bcd846f2611b85886e16000515c6cd691b24e00135b1ab1a86ab6a1aad980134b18b59c62b6a18ad9c62b6618ad3462a3b19a13062a37194d986523918a4e86445718a4e06312518a4d80134317d16c5f45317c9786035117c9585f24e00496c5e3591651b459461164d845934b1695f05a470168df05a364164d0c5916000495c5847c15159c54466150dac55c6a156da85434915315c5414800493c4e46b14a9104e453138d984e35e142d644e26613cda84f2661389384e12800492c4756a1339e04736b128da84a3661284d84a03e11cd4447343122d444726a11e8cc4705c00491c40d671031ac4525c102d5843b6110e58840a661091a84236a10293841132102090012430ef5ac3bd670eed983e4660eed783bb560ee9a83c2660ee9480123f0cb5ac39c700e69f032d670cad98384660cad78374550ca99835d660d719832a5e0ca9583345b0ced80334570ca4a00123300456c3116600452c2fd670be598011430044cc2dd6b0b759c0112b0a55ac2c17c0a559c2b4550a45982a4660a45782915600448c28249024d7c27239024d4c2546d0951842524e02494c1e24f08e9301e24b0895a02215c07891c1fb5407e9302024407e4901e2430784bc1e1270249441d26e0248ec15b6206cd341b345056d8015a6e056988193500569541824205695016b6005a9501582a0560a00923304e8ec1426c04e8cc09145044984123600448e4110380244fc102390331800f25c0329840d3600349800d2540329040913702edb00b24e0244bc090490240ec0903300415801c5b01e18801c5700696801a560171b4019570111980426600653c02d6a00a998019470060c40103e0020480003f 11 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 fullMask g_40 ep_40 1291 bds_40 (dagTraceF fullMask rootStock 10 f_40) (cur_40 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_40 : treeBlockF 1280 1291 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nj_40_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_1 (fun _ h1 h2 => treeBlockF_at nb_40_2 h1 h2)
theorem nj_40_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_2 (fun _ h1 h2 => treeBlockF_at nb_40_3 h1 h2)
theorem nj_40_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_3 (fun _ h1 h2 => treeBlockF_at nb_40_4 h1 h2)
theorem nj_40_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_4 (fun _ h1 h2 => treeBlockF_at nb_40_5 h1 h2)
theorem nj_40_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_5 (fun _ h1 h2 => treeBlockF_at nb_40_6 h1 h2)
theorem nj_40_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_6 (fun _ h1 h2 => treeBlockF_at nb_40_7 h1 h2)
theorem nj_40_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_7 (fun _ h1 h2 => treeBlockF_at nb_40_8 h1 h2)
theorem nj_40_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_8 (fun _ h1 h2 => treeBlockF_at nb_40_9 h1 h2)
theorem nj_40_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_9 (fun _ h1 h2 => treeBlockF_at nb_40_10 h1 h2)
theorem nj_40_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_10 (fun _ h1 h2 => treeBlockF_at nb_40_11 h1 h2)
theorem nj_40_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_11 (fun _ h1 h2 => treeBlockF_at nb_40_12 h1 h2)
theorem nj_40_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_12 (fun _ h1 h2 => treeBlockF_at nb_40_13 h1 h2)
theorem nj_40_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_13 (fun _ h1 h2 => treeBlockF_at nb_40_14 h1 h2)
theorem nj_40_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_14 (fun _ h1 h2 => treeBlockF_at nb_40_15 h1 h2)
theorem nj_40_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_15 (fun _ h1 h2 => treeBlockF_at nb_40_16 h1 h2)
theorem nj_40_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_16 (fun _ h1 h2 => treeBlockF_at nb_40_17 h1 h2)
theorem nj_40_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_17 (fun _ h1 h2 => treeBlockF_at nb_40_18 h1 h2)
theorem nj_40_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_18 (fun _ h1 h2 => treeBlockF_at nb_40_19 h1 h2)
theorem nj_40_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_19 (fun _ h1 h2 => treeBlockF_at nb_40_20 h1 h2)
theorem nj_40_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_20 (fun _ h1 h2 => treeBlockF_at nb_40_21 h1 h2)
theorem nj_40_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_21 (fun _ h1 h2 => treeBlockF_at nb_40_22 h1 h2)
theorem nj_40_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_22 (fun _ h1 h2 => treeBlockF_at nb_40_23 h1 h2)
theorem nj_40_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_23 (fun _ h1 h2 => treeBlockF_at nb_40_24 h1 h2)
theorem nj_40_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_24 (fun _ h1 h2 => treeBlockF_at nb_40_25 h1 h2)
theorem nj_40_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_25 (fun _ h1 h2 => treeBlockF_at nb_40_26 h1 h2)
theorem nj_40_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_26 (fun _ h1 h2 => treeBlockF_at nb_40_27 h1 h2)
theorem nj_40_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_27 (fun _ h1 h2 => treeBlockF_at nb_40_28 h1 h2)
theorem nj_40_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_28 (fun _ h1 h2 => treeBlockF_at nb_40_29 h1 h2)
theorem nj_40_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_29 (fun _ h1 h2 => treeBlockF_at nb_40_30 h1 h2)
theorem nj_40_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_30 (fun _ h1 h2 => treeBlockF_at nb_40_31 h1 h2)
theorem nj_40_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_31 (fun _ h1 h2 => treeBlockF_at nb_40_32 h1 h2)
theorem nj_40_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_32 (fun _ h1 h2 => treeBlockF_at nb_40_33 h1 h2)
theorem nj_40_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_33 (fun _ h1 h2 => treeBlockF_at nb_40_34 h1 h2)
theorem nj_40_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_34 (fun _ h1 h2 => treeBlockF_at nb_40_35 h1 h2)
theorem nj_40_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_35 (fun _ h1 h2 => treeBlockF_at nb_40_36 h1 h2)
theorem nj_40_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_36 (fun _ h1 h2 => treeBlockF_at nb_40_37 h1 h2)
theorem nj_40_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_37 (fun _ h1 h2 => treeBlockF_at nb_40_38 h1 h2)
theorem nj_40_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_38 (fun _ h1 h2 => treeBlockF_at nb_40_39 h1 h2)
theorem nj_40_40 : ∀ i, 0 ≤ i → i < 1291 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_39 (fun _ h1 h2 => treeBlockF_at nb_40_40 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 1291 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 1291 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := nj_40_40
theorem lb_40 : LowerBin fullMask rootStock g_40 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def wg : List Gate := [⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241864 * 2 ^ 32 + 4008241344) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241864 * 2 ^ 32 + 4008241344)) (12 - 1) := by
  rw [show canon fullMask (4008241864 * 2 ^ 32 + 4008241344) = g_40 by decide]
  exact lb_40

end PEqualNP.Outside.L_meta_88317

theorem PEqualNP.Outside.L_meta_88317 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 4008241344) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241864 * 2 ^ 32 + 4008241344) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88317.table2_from_lowerBin (4008241864 * 2 ^ 32 + 4008241344) 12 PEqualNP.Outside.L_meta_88317.root_lb PEqualNP.Outside.L_meta_88317.wg 17 rfl PEqualNP.Outside.L_meta_88317.wfits PEqualNP.Outside.L_meta_88317.weval
