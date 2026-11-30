import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82369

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

def m_1 : Nat := 0x88008800880088
def s_1 : List Nat := [0x8000800080008, 0x8800000088, 0x880088]
def g_1 : Nat := 0x800080088
def ep_1 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x88008800880088 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x88008800880088 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xc000c000c000c00
def s_2 : List Nat := [0x400040004000400, 0xc0000000c00, 0xc000c00]
def g_2 : Nat := 0x40004000c00
def ep_2 : Nat := 0x400080000000400000008000000000000000000000000000000000000000000000000000000040004000000
theorem epk_2 : ep_2 = edgePack 0xc000c000c000c00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc000c000c000c00 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x888800008888
def s_3 : List Nat := [0x80800000808, 0x8800000088, 0x8888]
def g_3 : Nat := 0x800000888
def ep_3 : Nat := 0x88000000000000000000000000800000080000000080000080000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x888800008888 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x888800008888 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xc0c00000c0c0000
def s_4 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_4 : Nat := 0x40000040c0000
def ep_4 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_4 : ep_4 = edgePack 0xc0c00000c0c0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x88888888
def s_5 : List Nat := [0x8080808, 0x880088, 0x8888]
def g_5 : Nat := 0x80888
def ep_5 : Nat := 0x8800000000000080080000000000008080000000000000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x88888888 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x88888888 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x4444444400000000
def s_6 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_6 : Nat := 0x4044400000000
def ep_6 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444400000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xc0c0c0c00000000
def s_7 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_7 : Nat := 0x4040c00000000
def ep_7 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xcc00cc00000000
def s_8 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_8 : Nat := 0x4004c00000000
def ep_8 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_8 : ep_8 = edgePack 0xcc00cc00000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xcccc00000000
def s_9 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_9 : Nat := 0x44c00000000
def ep_9 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_9 : ep_9 = edgePack 0xcccc00000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0x4444444444444444
def s_10 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_10 : Nat := 0x4044404040444
def ep_10 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x4444444444444444 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_10 : ∀ b ∈ bds_10, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x8888888888888888
def s_11 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_11 : Nat := 0x800080888
def ep_11 : Nat := 0x8088000000008000008800000000800080080000000080008080000000000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x8888888888888888 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_5
theorem sub_11 : ∀ b ∈ bds_11, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_11_1 (Nat.sub p 32)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_12 : Nat := 0xc0c0c0c0c0c0c0c
def s_12 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_12 : Nat := 0x4040c040c0c0c
def ep_12 : Nat := 0x408080000000408000008000004000800080000000000000000000000000000000000000004040004000000
theorem epk_12 : ep_12 = edgePack 0xc0c0c0c0c0c0c0c g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_4
  · exact lb_7
theorem sub_12 : ∀ b ∈ bds_12, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_12_1 (Nat.sub p 32)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 43 bds_12 (dagTraceF m_12 s_12 6 f_12) (cur_12 0) s_12 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 43 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := nj_12_1
theorem lb_12 : LowerBin m_12 s_12 g_12 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcc00cc00cc00cc
def s_13 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_13 : Nat := 0x4004c000c00cc
def ep_13 : Nat := 0x8008000000048000000c0000000000000000000040008000c000000000000000000000004004000000000
theorem epk_13 : ep_13 = edgePack 0xcc00cc00cc00cc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcc00cc00cc00cc00
def s_14 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_14 : Nat := 0x40004000c00
def ep_14 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
theorem epk_14 : ep_14 = edgePack 0xcc00cc00cc00cc00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccc0000cccc
def s_15 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_15 : Nat := 0x44c00000ccc
def ep_15 : Nat := 0x880000000000000000000000048000000c00000040800000c0000000000000000000000044000000000
theorem epk_15 : ep_15 = edgePack 0xcccc0000cccc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_15 : ∀ b ∈ bds_15, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccc0000cccc0000
def s_16 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_16 : Nat := 0x40000040c0000
def ep_16 : Nat := 0x40800000000000000000000000400000008000000040000040c000000000000000000000004000004000000
theorem epk_16 : ep_16 = edgePack 0xcccc0000cccc0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcccccccc
def s_17 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_17 : Nat := 0x40c0ccc
def ep_17 : Nat := 0x8c000000000000800c000000000040c0c0000000000000000000000000004000000
theorem epk_17 : ep_17 = edgePack 0xcccccccc g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc00000000
def s_18 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_18 : Nat := 0x4044c00000000
def ep_18 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_18 : ep_18 = edgePack 0xcccccccc00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_8
  · exact lb_9
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_18_1 (Nat.sub p 32)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 43 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 43 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := nj_18_1
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccccccccccc
def s_19 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_19 : Nat := 0x4044c040c0ccc
def ep_19 : Nat := 0x408088000000448000008c000040048000800c000040408040c0c0000000000000000000004044004000000
theorem epk_19 : ep_19 = edgePack 0xcccccccccccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 7, g_11), (m_12, s_12, 7, g_12), (m_18, s_18, 7, g_18), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_10, s_10, 5, g_10), (m_9, s_9, 4, g_9), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_5, s_5, 4, g_5), (m_8, s_8, 4, g_8), (m_0, s_0, 4, g_0), (m_7, s_7, 4, g_7)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_12
  · exact lb_18
  · exact lb_13
  · exact lb_14
  · exact lb_15
  · exact lb_16
  · exact lb_17
  · exact lb_10
  · exact lb_9
  · exact lb_2
  · exact lb_1
  · exact lb_4
  · exact lb_3
  · exact lb_6
  · exact lb_5
  · exact lb_8
  · exact lb_0
  · exact lb_7
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb51b5034e79113c809cc3488be2838fbb1709ab467da006d00065062f6657310b8825c00ade05621ab00257812b60d5b00ab8455412648d055a59531d1f0532c01500001 0x31b800c6209917825452002db80db6a016d9800b62016d7801b5a006d5823352012d3805b4d012d3010b4a016d1805b45016d1005a4d01691402a3e00a8f40096e0365a80d9660025882115e0065680195607c5480594e0165340593e0424f40393c0164b80292a00a4980292200a1a80786600a134028450160f80283d0160b80282900a0880282100a0740281900a0540281100317c0ac5b00715c00c53002d7c00b5e012d6c04b57002d4c00b52012d3c0ab4e006d2c01b47012d0c04b4200297c0da5b01695c00a5301693c01a4b00691c0aa430128fc04a3d0128ec04a370168d402a3300257c0095e01256c0495a01255c0895600254c0095201253c0a94e00652c0194a00651c0194601250c049420124fc0493e0124f40492f00e4b80292b00a4a80292700a4980292300a4880085f00a16c0285700214c0284f00612c0184700a10c0283f00a0f40283b00a0dc0283500a0cc0282f00a0ac0282700a08c0281f00a0740281b00a0640281700a0540281300a04404a3c00a8d01b14c00e5100392c0124a01292400e4801b24801290004a3c04a8e003a340128c000b6e036da805b66002d8801b5e006d6801b56006d4805b4e070d2805b4602ad0805a5d00696801a5600695405a4e01a90802a3e00a8f40096e01a5a80d9660025880195e0165741a14e01a5281094601a5080593e01a4f41293c0064b80192d00a1a80d8660160f80283d0160b80282900a0880282100a0740281900605402811032d380cb420168f405a350025780895a022558009520325380194a0065180c9420124f80293a00a4d80293200a4b80292a00a4980292200a1680d8560160b80282200a0740281900a054028110331780cc52002db80db6a016d9800b62016d7801b5a006d580cb52012d3802b4a00ed1804b4200696801a5601693805a4d01691406a4200a8f802a3d0025b80696a036598009620325780195a00655806952016518059450164f80693d0604f00592e01a4b40286a0361980583e00a0f40582e00a0a40282200a0840281d00a0640281500a0440cc5e03314800b6e036da805b66002d8805b5e006d6801b56032d4804b4e00ed2803b4600ad0806a6a01699805a5e01a94805a4d01a92805a4601691405a4400a8f802a3d0025b80696a036598009620325780195a006558069520165380594d0164f80693d0424f00592e01a4b40286a0361980583e00a0f40582e00a0a40282200a0840282000a0740281900a0540281100717807c52006d7802b52002d3800b4d0228f410a3500257806959002548009510025400194e0065080893a01e4e41193801e4d80793102e4a80792601e1780685901e148068510321400583d0160d40281e00a0740b1400284c00583401e93807a4201e5380794201e1380784204c0f80a0320020a80082600a0680281600b16402c51022d641435100297800a5d01e93807a4201e57807959022548079510485400094e0025080793e0244c80392a00e4980585d0161540784e01e1080281e00a07408b58002d40009600025400393c00e4c0039280321800813001a1000084001a1400f26c01e99000a5c022950009600025400714002e4e00e1280164900c8600340a0058240164d0038240020900281402cd400a05000e0900825c0325400592400e0900d84c00207002c5e00317401b5e01ed4800b4e006d2400b42002d0400b40002934092450068e40723101e5780695901e548069510325400094d0165140593d0064d40785e01e1480084e01812400842002104008400060f80583d00e0a80382600a06801816002d3c00b4b032d2400b47002d0c00b4100293c00a4b00291c00a430328fc01a3b0068dc0ca3300253c0094b00251c009430164fc0793e0064ec0193701e4cc0c9320164bc0792b01649c0792300213c0084d00212c0084700a1140084301a0fc0183b0060dc0683301a0bc0682b01a09c0682301a07c0781e01a07400c5f00b17800c5d006d7c07b5b006d5c07b53002d3c00b4b054d2400b47002d0c00b4101e97c07a5b01e95c07a5300293c00a4d00292c00a4704491400a430408fc01a3b0068dc0c23300257c0095e01e56c0695900255c00953002548009510025400094f0025380094b01e5240094700250c00942002504009400164fc0793e0064ec0193701e4cc051320164bc0792b02e4a80592701e4980792301617c0785e01e16c0685900215c0785301e148068510101400084f0021340084b00211c0584500210c0583f0060ec018370360cc0582f0360ac0582703608c0281f00a0780281d00317c0cc5b00715c00c53002d7c0db5b036d5c00b53032d3c01b4b006d1c0cb4300297c05a5b01695c00a5301693c05a4e00692c01a4701690c0ca420168fc05a3b0168dc05a3300257c0595b01655c0095301653c0194b00651c059430164fc0593b0164dc0593300a4bc0292e00a4b40085f01a16c0685a01a15c0985600214c0684f00612c0184701a10c0683f01a0ec0683701a0cc0282f0020b80082d0020b00281f00a0780281d00317c7f45b00715c00c53002d7c7d35b1e0d5c00b531d8d3c01b4b006d1c6934300297c00a5e03696c6525a01695c5425600294c00a5201693c5324e00692c01a4a00691c01a4614090c372420168fc3623e0bc8ec2b23a0168dc272360788cc1d23200257c0d95b01655c0095301653c0194b00651c191430164fc1713b0164dc1613300a4bc0292e00a4b40085f00a16c0285a00a15c0305600214c0284f00612c0184700a10c0283f00a0ec0283700a0cc0282f0080b80282d00a07c0201e00a06c0281900a04c0281200a04400b4ffb4d2c01b47002d0c00a4ff9892fc824700290fc223f0068ec01a37e908cc0094fe5c52f5714700250f4b13f0064ec01937c2c4cef812fb7c4aecb127a3848c0084f00a12d6504700210d3003f0060ec0183700a0cd1802f00a0ac9c02700a08c8201f00a06c0101700a04c0001f 17 131071 7 127 11 2047 22 4194303
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a00cb8325c012d0296804b00a4e14fbd76da0b5e1dad04d6806904b44099814b13658802a0493a2c72d52f54132906f54124b08418322017040709034080e1807000007 0x1a407e8d0031800e2c05c507c6a0169300d200494c07270ec4c03c2601840742a8f04f0249e3a13409498ec91004b639164442b8324f0149a0392c050301e050062f80c5e038b60715c062980c52016bf38d6e51ab80b530369e06d2c0da481b470368718d04052f8ca5b0b4ae0294c0d2785a4d034960691c0d2281a430b47e328ec2d1b8ca33012be0257a28ad8895a882ae2255804a9809520329e065382ca6c213f0927d004ec1c9d3d1370726ce04cc24990192f0325c0a4ac1495019270324c0648c0c910085f050b60a168142b85056010a60613c14268184b0308e061140c218283f050760a0dc14198282f1905c0a0ac0c1382823050440a07c140e8181b030320605c0c0a81813030220317c562d81c57018a602d7c25ad84b57016a612d3c0da581b47096860297c052f04a5b094b41295c452b00a53014a41293c552701a4b034940691c0d2304a4309484128fc251f04a3d012be1656c2cab809530b29e0652c0ca3859430527e124ec249b849330924e124982c928085f050b60a15c04298284f030960611c14218283f050760a0dc1419828270904c0a094140f8281b0502e0a04c0dac343500b69816d102d220493c0f08816d101ca234450624b80695198a60394403258124a00c92019200b488025100d2c3125003498069200d2204a400d29016510142407844018dc03188862f35452016dc36da82db300b620b6bc06d680dab323520b69c16d342da603b460b68a0ed1085a105a4d0b48a0a8f8151e8096e1b2d43659804b13015e032b40655884a9059460b28a164f8849e8493c0b25c0a4a8149302922050d41e1981426828450b07c0a0f42c1702829050440a084140e828190502a0a04405af00b520369c0ed342d1e85a3503294065240ca3039415c26c0e4d4249702922050b42e158141e82835016bc22d6845ab00b520369c0ed341d2681a450747a068e40d1a81a310b27a124e42c9a84931050b42e158141e828390506a0a0c4062f8bc5b038ae0314c05af80b5e076b60ed5c05a980b520769e0ed380da581b4707686b4d08052f8ba5b0b4ae0294c2d2781a4b0348e7090c1d1f85a3d054760e8dc1d1a83a33012be025781cad8395a072ae2255804a9809520729eb05380ca58194a0328e065181ca1839420726e0e4d81c9a8392f0925c0a4ac1495029270524c0a48c14910085f050b60a168142b8b856010a60a13c0c2581847050860a0fc141e8283b0506e0a0d414198282f050560a09c14118281f0503a0a06c140c828170502a0a04c140883b4f0369606d1c1da188a4f034960691c452180a3f074760e8dc1d198594f032960651c2ca18393f072760a4dc1c998592f012561649c2c918284f030960611c14218283f050760a0dc14198282f010560a09c14118281f050360a05c140980c5e178b407158062903b4d0369206d141da080a5e114b422958052901a4e0749a068f81d1d01a3603464165340ca4819450b282164b40c9481925032420a1683c2b0284d030920611414208282d03052060940c1080b4f076960ed1c05a180a4f174962e91c052181a3f074760e8dc1d198094f0b2961651c04a18393f072760a4dc1c998592f032561649c2c918084f050960a128142387846010860a0fc141d82837050660a0bc0c1582827050460a07c140d82817050260317c5e2d81c57018a602d7c05af03b5b116b40ed6551ac03b57076ac02d4c05a903b51016a00ed3c1da701b4b036940ed240da401b470368c0ed0d49a103b41506800297c1d2d83a57014a60e93c0d2581a47074860e8fc1d1f03a3d012be1656c2cab809530b29e0652c0ca3859430727e0e4f82c9e8392f072560a49c1c918085f050b60a168142b87856010a60a13c0c2581847050860a0fc1c1f0283d0505e0a0ac1413828230503e0a06c140b828130b69816d101c9e01b58486a012d302da205a44032880e4f03c2205a440328891140252610a44442b8065501c9601928032480648004a201a58444a0069300d2401a4407480025b074b22013c0d2580a490140c06814 17 131071 7 127 11 2047 19 524287
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9a8a5a8a501a1089d879c829c809c809b03940e6fc94d45488945862a372981240b220422001f851a0b1981190119000b1c0885058605800286020100040000 0x2d3c05a580b47016860293c052580a4701486068fc1d1d81a37074660253c04a580947012860e4fc1c9d8393707266164bc0c95819270b2460213c042580847010860a0fc141d82837050660a0bc0c1581827050460a07c140d808170502602d3c05a580b47016860293c052580a4701486128fc0d1d81a37094660253c04a58094701286164fc0c9d819370b266124bc249584927092460213c042580847010860a0fc0c1d81837050660a0bc141582827050460a07c140d808170502612d100e365c460156d80eda02db203b60074d812980052e08a5407489604a02c92028280f04806d300d2658350094a15c5700e365a460076d812d82c93604a680b4c812980052e08a54ac25016490141407824018be17178062e81b5f0b6bc06d740dae05b5b0b6b206d5c0daa85b530b6a590d46f9a800b4f0169602d1c05a185a5f0b4bc0e976f12e05a5b094b21695c1d2a85a530b4a412946e92800a4f014960291c0521db23f03476068dea9198595f0b2bc1657404a78094b0128e0250c2c9f8193b0326e164cc2c978592b0b24e1648c142f8585e050ba0213c042580847010860a0fc0c1d81837050660a0bc141582827050460a07c140d80817050260317c0e2d81c57018a602d7c05af05b5b0b6b416d5c45ab00b53016a406d3c0da705b4d014be3696c6d2b80a530349e0692c0d2381a430b47e0e8f42d1d84a390b46e0e8d42d1984a31012be1656c2cab809530329e0652c0ca3819430b26e164d82c9a8592f0b2561649c2c918085f050b60a168142b87856010a60613c0c2581847030860a0dc2c1b028350505e0a0ac1413828230503e16078140d81817050260a049a1ac243500b69816d102d2205944032781e110641e3324809480068f00d1c03a3403460035b806b101c59a48a202db86db505b66016c406d782dae85b5c036b406d580daa81b540b69cc8d282da3233420b4ba06954151f02a3d012dc365a86cb300962032bc1657688a71094a2128c7c5080c9f0193d03278064b8149501926032440a1a83c330285d030aa160f8141e8c83c0b05c0a0a41411028210503a060640c0a81811092880358279ae01b54112d00258024a603944092782e4e05c9a049300b4880e5101c9a0b054092a8024d014920a0540d028071b26a304c16c072d00e59258b00095c112a8124f01c9a090540b4680a0a005af00b520369c06d3465248ca410b47b248ea411b05a350b4690c5341ca5039467c28a164f41c9d039360b26a0e4d0142d070560507a0a0ea381b028351905c0a088053608a641b2b8024b0303200c6c018c00314004b608958012a10d1400dac05b5082290125001c9a3c134824980e91188ae0492c 16 65535 7 127 11 2047 19 524287
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c843ecf1f600f58b7a80b92859072c78154de29c15490a99964cc02581d250e9280454821a210b048482404417320b30c59802a450ad4c34441a000d0005c18280c0028 0x453400a60034b13c9402d260aa480b4882e90076b480d61018dc031b4763280c62016cc3ad97f1af01b5a036ac3ad4805a700b4d014dc029a86d3488a68014cc02988053080a601b4bc069680d2b4e2520949c0e9281d2304a420947c168f4251e0ba3a1b4722e8e05d1b05a350b468128c86d1884a300b27a1a4e42c9a869310525c0a4b40435008660507a0a0e4141a828311b05c0a0b46c0f02819050240a0440d2c4d2500b499f09202d224b2400d29016510a032028480f0884c15005af0eb59016a402d4404af0095a012ac0254bd0a70194a0328d2c508249f0093a0126c024c81c970292a0524c0a488042e8085a010ac0a154902a0d82e050520a08814108281d050320a05414088ed6e01ada071b4763481c65f68c202db805b680b5e1d6b202d4805a88da6e0b4da169b01d350da69074d00e9982d3283a641d4c436987c93000a5e014b40295805290da4e034940691a512104a3e074740e8d825190596d0d2d21659434b08292e0525a0a1b4143482865050c202174042d00856050aa441506c170282d1b03c0a06414090281107278031b876350ec66018c407178862e81b5a036b206d5885a881b460368a029bb41355b266014c4069780d2d01a56034a40e9382d2683a4c15495dc92455240aa460b48a169101d2110a4107480128f81d1d10a39074700e8d8251926231154601653434a4859450d282324e464988292e0525a0a1a880330284d050920a11414208c82e0505a32078140c8281205022065601ca80194803280164d0249e02928052401a07014080095e112b42255804a90194e03294065180ca10193e032740e4d80c990492e052540a49814910285a1c0ac0a074140c8281505023c8da005b001b58076a00ed200da02023c924a012900251e04a300b2680a0e3601a6725aac4ac069380d2104a3e09465bc4b834968285a1a0ac1a0b814168681e050320a048140886a3c902a01250014980492c092400a0a3581204930092400a080240802a3c8e2a01250024980492c09241b00a3581210c5d038b4071580e2a80b6e1d6d43ad9805b101b5e216ba06d380da680a6ecc4d554998053101a5e034b4069640d2c01a56034a548946312804a4e07494d4925692403a460948494904252004a3e0b47a128f3a91d74239e6471c48d82d1a85a34094647c8c425180c94919282164f7809d06939dc271b44d82c9a859340d2620a4b814968286a180cc0a0f4141d0283905071a80d8141a8783405062320b814168c81e050320a048140880c6c118c80e53044a40a9440728022da005b0672380b468124f0449c0d934092600a0e03c1a00c5f018b623164062b80c53018a202d7c05ad88b59016ae02d4c05a8e834f0369606d1f31a180a5f014ba0296c052b85a55014a61693c0d2581a471b486168fc6d1d85a371b4660255c04ab059551129e365380ca58194a0328e0651844a1889421127e124f8449d8393a1126e0e4d84499849320125e024b814958292a0124e02498049180922010be02174042d80857050aa0214c14278184b0308e0a10c141f8283b0506e0a0cc14178282b0104e0a08c140f8281d0103602064040b808150102602044062f00c5a018ac0314805af00b5a016ac02d480da705b4db849a069240d22da2410747a128e41d1a84a310b29a065240ca2859410b27a064e40c9a819310509a061240c22828410507a060e40c1a81831118b0031402ca6019400f09806100052e08a54b0250164901414078240169e02d2c05a380b430149e0292c052380a43c647f888ef091be02330129e0252c04a3809430b27e064ec2c9b859330b25e164ac2c93859230109e0212c0423808430507e060ec141b828330505e0a0ac1413828230503e0a06c040b82813 17 131071 7 127 11 2047 19 524287
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa554e763e9432e4d868b7022b8483ee20a0b7b0f1d03873a0dce016c0f18bc96261185885714d5a045660555884b93d0dc139544c4c12e260914f1bf0c4a4b0932c2480082200041 0xc5f0162f003174036be07b5b00dab81ed4c0169e00b4b581a4802d1c0168600b410052f8029780f4b604a590052b80294c014a400a510052800293c0149c00a4b03d2480291c0148600a42005208029000747e07a3e00d1d8068dc0f466ae23201caf81e5780f2b604959004ab81e54c0f2a404951568a800253c0129a0094b004a380e514012860393f00c9d8064dc172660292f0149700a4b40f0be0785b03c2b81e14c0109e0084d0042580211d4c08a008435281f8060ec0306e9f03303c178360b4070560382703c1281e08c1703e0381b01c0b82e04c018be0ac5b00e2b80314c016be03b5b01dab802d4c0769e03b4e00da5806d1c076860ab420052f80e96c074ae00a5301d2780692c0348e03a430151f80a8f80547a0095f024ad812568092ae0b956004a981253c0329601947024a180a4fc0127c0093d0049e00a4bc0525c0292d0042f82e16c170ae008530542780612c0308e0a84301c1f80e0ec0706e0383301c1780e0ac0704e038230240f81206c0902e048130062fc5516c038ae00c53005af802d78176b71435a01dabc2cd58016a600b5201da7c28d380369601b4a00da3806d1a10686fb3420052f82e96c074ae00a5301d2780692c0348ef92430151f80a8f80547a0095f7a8adbb055c012a6e714f00ca580651d96286c413f5f09e80e4ed0e272039371389aad44cd68262b212f01c9580e49d622460085f0142d80a168050ae9e0560042980a13c03096018470142180a0fd3a07c0283d01417a740b805056028290141180a088050420281f0140d80a05c050260493c0349c0264d0092600283803c1a0035b801ada01d65006b1003198038ca00c5e0062e83ada4016c20eb4d4d9a4842d141d68206a69005308169340d49205a45035208025b8012d406969044b4002598012c400961004b0006578032b40195600ca90225381329a0894c064a501a5240d2900e94604ca28265101128406941034a002a4f8172740b9360549900a4b80525a0086d01432806178030a40284d0142480a114050820282a01414832098050420c8160140a8265300d29009944034a003b5a401ac200c6e0063683b194018c400b66075b2a64d78036b401b56075a9002d380169a05a3d0351c8168d40d4620096e004b5002598012c48d15e00cad0065581f2a40494e01ca500e518092840493e04c9e8124f017274069390349c02e4d81326a099340249901a4c4092600292e0149683e178050a40283d0141c80a0d4050620282a01414836098050420d8160140a81a9200b4888c15c00caa0265300d29009944034a000a1400f09802840076b70035b4038da0ec6900e32a5d184016dc00b6d005af03ad64016a400b5102d3681a9a40b4ca06a61074b70265b4132d80396a034b480e5a0072cc0996501cb203a5880d2c206960004af002568012ac00952458a70065280328c0f9420249f00e4e80726c049320149700a4b41d0dc0286d03c3600a1a4050ca028620143080a180010ba0285507c2700a108050540282906c1300a0841b02c028150063703b1a81d8cc00c6200e2f043174036b401b5900dab042d440368c01b4502d2681a9240b48a06a410351c81a8c4012dc0c96a480b3002588032bc0195a00cab0065480729c0994d01ca602a5280d29206948054a30265141328803942034a080e5000927c0393a01c9b0124c80525c0292d00c2f0061480509a028490142280a10405054028290641300a0841902c028150351e0124b00924006a3c0862e807168038ac01c55005b703ada81d6cc00b6200daf042d740369c01b4d0352481a9040b47a0ca3a0351c81a8e12846c05a3504d1a01a8c4012dc0c96a478b3002588032bc0195a00cab0065480929c0394a01ca30125080927c0993d0249e0324e80d272069384989b0264d41326804932034988124c00525c0292d00c2f0061480507a028390141a80a0c405054028290641300a0841902c028150062f80316c118b200c5700629803144016be00b5b005ab802d4c1969e01b4b00da3832d0c014be00a5d0052d80295c0d4aa00a530352780692c0348e06a430351f81a8ec0d46e06a33004ab8025580d2aa0694f064a700652c032940194700ca301a50c0d2840693f0249f01a4ec072740693701c9b01a4cc092640692f0349701a4b4010be0085b0042b80214c0509e0784e00c2580611c05086028420141f80a0ec0506e028330041780a0ac05054028270341300a08c0502e068160140a82adb0076d008b6401db003e9b0094d008a6402530002970114a80692804c9200317c0d8bc00c5d00daf806d74116b608b5900dab806d54116a60fb51005a7802d2c0168e00b430452f80e974114b604a590452b80e954114a604a510052780292c0148e00a434811f8068ec0346e8f233004af802574052b602959004ab802554012a600951004a780252c0d29200947004a18025041327e0193b00c9b81a4cc1325e0692b04c9381a48c010be0085d0042d802164050ae02855004298021440109e0084d0042580211c0508a008430141f83e0f803076018370141980a0c80505e0282b0141380a08c0103e0281b0140d00a05c1302c0281304d260129201748804a4001da20071b1188c00cb6c01db400ed90136c00786c0143000317c038b601c5700629802d7c016bc09b5b045ad026d5c116ac00b53005a9006d3c0369c06b4d0052fa3496d164ae00a5300d2780692c0348e01a4304d1f80e8f41347604a3904d1b80e8d41346604a31004af81a56c132ae0095300ca780652c032920194700ca181a5040327e0193d00c9d8064e40326e019350149980a4c41325e0692b04c9381a48c010be0285b0142b80214c0309e0284d00c2580611c0308a018430141f80a0f4030760183900c1b8060d403066018310141780a0ac0504e0282300c0f80a06c0502e028130062f80716c038ae00c53005af83ed6c1f6ae00b5300da7806d2c0368e01b430052f81a96c0d4ae00a5300d2780692c0348e01a430351f81a8ec0d46e06a33004af8025780d2b60695a034ab822558012a60095200ca78065380d29a0693f0249f01a4ec072740693701c9b01a4cc092640692f0349701a4b4010be0285b0142b80214c0309e0184b00c2380610c0507e0283b0141b80a0cc0305e0282b0141380a08c0502e068160140a80317c158b601c5700629802d7c096b604b57005a9812d3c0369601b47025a180297c014bc04a5b0252d01295c114ac00a530052901293c1549c01a4b00d2500691c0348c04a43025210128fc0947c04a3d004af81a56c132ae0095304ca780652c0328e069430149f8124ec0d27204937024998124c40525e0292d0149580a4a40924e039250149180a484010be0285b0142b80214c0509e0a84e00c2580611c05086028420141f80a0f405076028370141a80a0cc0505e0282d0141580a0a40504e028250141180a0840503e0281b0140b80a04c018be0bc5b00e2b80314c016be03b5b01dab802d4c0769e01b4b00da380ed0c014be06a5b0352b80294c0d49e01a4b00d2381a90c0747e02a3b01d1b80e8cc012be0095e01cad80e568072ae08956004a98025480729e0c94e00ca58065280328e0194601ca180e5080726e0393601c9a80e4bc0d25c0392d0042f80a16c050ae008530142780612c0308e028430141f80a0ec0506e028330141780a0ac0504e028230140b80e0580502a03b4d00da2802978114b408a56005290069380749a01a3e01d1d0068d80346403939034988124b40d2520492503490806124050820282d0141480a0940504200c5f05e2d80715c018a600b5f005af00ed6c116b403b5701dab002d4c016a403b4f01da7006d2c0369401b4700da300ed0d0c68400a5f01d2d80e95c014a603a4f00d2580691c0748603a3f01d1f00e8f4012be0695b04cab80254c1329e0194b00ca381a50c0727e0493d0149d80a4e40526e029350149980a4c40725e0392b01c9480a49c07246069210042f80a16c050ae008530142780612c0308e028430141f80a0f405076028390141b80a0d405066028310141780a0b405056028270141280a08c0503e0281b0140b80a04c018be0ac5b00e2b80314c016be04b5b025ab802d4c0969e01b4b00da3812d0c014be06a5b0352b80294c0d49e01a4b00d2381a90c0947e04a3b0251b80a8cc012be0095e024ad812568092ae08956004a98025480929e0a94e00ca58065280328e01946024a18125080927e0493e0249e8124bc0d25c0492d0042f80a16c050ae008530142781e13803096018470142180a1080507e0283b0141b80a0cc0505e0282b0141380a08c0502e048160140a80317c038b601c5700629802d7c0f6b607b57005a9806d3c0369c02b4d0052f83e96c1f4ae00a5300d2780692c0348e01a4303d1f81e8ec0f46e07a33004af81a56c132ae0095300ca780652c0328e0194303c9f8164f40d2760793a03c9b81e4d80b26a0193304c9781a4ac1324e069230042f81a16c0f0b40785707c2b00214c0309e0784d00c258061280308e0184600c2280610c0f07e0583d00c1d8060e80306e0183600c1a8060d0030660782f0541701a0ac0f04e0682303c1100a07c0503c0281d0062fa6916c038ae00c53005afa60d6d2c6ae00b534a9a7806d2c0368e923430052f81a96c134ae00a5304d2780692c0348e06a4304d1f81a8ec1346e06a33004af8025780d2b69115a04caba38558012a60095204ca7a28538032960194a00ca38065180d2868914204c9fa204f80d2768713a04c9ba144d80d266841320149780a4b80525a0085f0142d80a15c010a60284f4182700612c0308e028430142100a0fc05076028370141980a0ac05054028290141380809805046028210140b8080580502a08a680053002e9200948004a3c4091c0168d00946000d6e006b680759401ac400c6600e32803178018ba0eb69005b083ad350069210b45075a08029b8014d40da6904534002998014c400a6100530006978034b401a5600d290229380b49a05a4c07525036924234900da4602d22816910114840da410452002a8f8174740ba36055190325a4012c20594d034a48165140d2820292e014968021b4010d400866014328541900509a028490142280a1041905c0282d0640f00a0640502402811 18 262143 7 127 11 2047 21 2097151
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf655f189f003ef02eb08ea81e786e780e407c9369fd3919c79315eb54f1f4e023ca3262d248324801e8c1d821c821b030e990a8808840880078207010681000d 0xc5f0dc5b01c5700c5300b5f0bb5b03b5700b5303b4f01b4b01b47c234300a5f00a5e05a5b05a5a05a5708a5600a5300a5205a4fc124e01a4b01a4a01a4701a4605a4305a4205a3f04a3e02a3b02a3a02a3702a3602a3302a320095f0095e0595b0595700953009520594f0594e0194b0194705943bf1420293f0393b0393a0393703936059330392703926039250085f0285b0285a028570d856008530284f0184b01847028430283f0283b02837028330282f0282d0282b02829028270282502823028210281f0281d0281b028170281502813bb25006a3809a34b915c019540593c01938019340193003b4c03b440593c03a340192401c58bb45003a4803a4403a340594c019240782400a4401b58b935001b4c01b4801b4405b400096c0e964b714c0493c02934028180481400c6e0bc6a03c6600c6203c5e01c5a01c56bd45202b4e02b4d00a6e00a62bc25eba25209a4d03a4a03a4903a4803a4603a4503a4403a3a03a360096e0b96a0b96600962b815e0195a01956b61520394e0994d0594c0393e0293a02936029320392e0392d0286a078660384e0284d0383e0283902832028310282d028250281d02819028150281100c5f0cc5b01c5700c5300b5f0bb5b03b5700b5303b4f01b4b01b470cb4300a5f00a5e06a5b06a5700a5300a5206a4f0ca4e01a4b01a4706a4306a4206a3f03a3b03a3a03a3703a3602a330095f0095e0695b0695a069570895600953009520694f0c94e0194b0194a019470194606943069420693f0493e0293b0293a029370293602933029320392f0392e0392d0085f0285b02857008530284f0184b01847028430283f0283b02837028330282f0282d0282b0282702825028230281f0281d0281b028190281702815028130281109a4e0aa4203a3a03a360095e0895a08956009520a94e0194a019460a9420293e0293a02936029320392e0292a02926029220285a0b8560383e028320281d02819028150281100c6e0bc6a03c6600c6203c5e01c5a01c560ac5201b5a01b5602b4e02b4d00a6e04a6a0ba6600a620aa5e01a5a01a5604a5203a4e04a4db324c03a3e04a3d0995e0a9520294d0394903945069410393a03939039360493103926039250286a0b8660384e0284d0383e0283902832028310282d02829028250282100c6e0bc6a03c6600c6203c5e01c5a01c560ac5204b6a03b6603b5e04b5202b4e02b4d0aa5e0aa5205a4d03a4903a4502a4104a3d03a3a03a3603a3503a340096e0496a0b966009620a95e0195a01956049520394e0494d0994c0393e0493d0392e0392d0286a0b8660384e0284d0383e028390283202831028300281d02819028150281101c5e07c5201b5e02b5200b4e00b4d00a5e04a5900a5200a5100a5001a4e01a4208a3a07a3911a3807a3607a310795e0495907952049510a9500393d039350292e0292d0883d098350d82d078250b94c0092c02c5e00c5d01b5e07b5200b4e01b4900b4200b4100b4007a5e04a5907a5204a510aa5000a4d03a4503a3d01a350795e079520094eaf1490094200941009400193e0393d0292a019260084da704501839a40310581d0581500b4f00b4b0ab4900b4700b4300b4100a4f00a4b00a4700a4303a3f07a3e01a3b01a3707a330aa320094f0094d0094b0094702945009430493f0193b01937049330492f0792e0492d0084f0084b00847008430a83f0183b018370a8330782f0382b03827078230481f0481b0481704813a9240a82300393407a4e07a420794e07942ab13ea81320292a029260784e078420081d0081503a34058140292400814a9350a81500581402c5902c5108b59ac35107a5e07a5908a5207a51aa25000a4e00a4207a3ea72320395d039550794e079420292e0292d0085e0085d0784e078420582d0582508b5800b5000a6000a5003a3c05a300a9600582c0ab50a305c0383403824a323004940009400495000b6000b50a43400aa600d93ca206c078640085c08854a103c03834a002c03824 16 65535 7 127 11 2047 20 1048575
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f058c85819681807e077d817a077a007a007a0078837880709070016c086c006b026a026608424842003d893c82378a36823307183618001408091609000012 0x6a4c02a3802a300482c0282001b5805b5001a3c01a300393400a5e08a5a08a5600a5201a4e01a4a01a4601a4204a3e02a3a02a3602a320192d0192903925019210285aa10560282d028290282502821db46800c6001c5805c5005a4c01a40b714c03944d945006a4006948069400393402818ce014d6350d525c06950d735ad435601b4e01b42d323e04a3d06939069310285aa00560483e0283d0482e02829028220282102818d135002b4006a300494c039380693002818cd014069300483002a3006820cf45006a40069400684806840ce03ccd0340281c00c6ee646ae346600c6201c5e01c5a01c5901c5801c5601c52e2451df45002b4e02b4d09a5d01a5a01a5601a55c524e05a4dbf24c06a4905a45ba24206a4106a400aa3e0aa320096e0e96a0e966009620195e0995dde14edd14ddc14c0394a069490394803946da14503944b614206941069400493ed813dd213c0393a03936d013503934049320192e0192d0286a9f0660a84e0284d0a83e0283902832028310281d0281a0281902818cc016028150781402811c835c01b5401a3c06a3801a3401a30c6150ca1280592403b4400a4401b58c835001b4c01b4801b4406b4004a4803a440284807844039440392401c58c645006a4c0394803944039340781400c6e0bc6a03c6600c6203c5e01c5a01c56c945202b4e02b4d00a6e09a6a0ba6600a62c725e01a5a01a5609a5203a4e09a4d06a4c03a3e02a3a02a3602a320096e009620995ec51520394a0394903948039460394503944099410393a0393603926039250286a078660384e0284d0383e0283902832028310282d0282902825028210281d0281504b4c02b4405a3c04a3812a3404a30c31280592400b5e08b5a08b5600b5201b4e05b4d03a3d04a3903a3504a310594d019450393d0193901935019310285a0d8560283d02839028350283101a4a01a4901a4605a4104a3e02a320095e009520194e0594d0393a0393605926c01250285a0d8560281d02815 16 65535 7 127 11 2047 20 1048575
def cc_19_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa80f982f48ac957c606aeafa90ba881a48886bc8680810b808170216e046e006b85660b49b9468646014208418123bc1e8a1b071a02130e0e890e800e01001c 0x69287f09201a8e1fe4680096c7e8b22e4570152980294402c9e00a0600f02800c5f0062f00716c038ae00c5300629002d7c156b603b57005a9806d3c0769a01b4b00da3806d140368600a5f0052f41c96c114b5062570452b00294c014a401a4f00d2700e9340347e01a3e0151d80a8e80346e01a3600d198068c8012bef815b768ab80254c0329e0194b00ca480651c03286df1410549f80e4ec0726e0a933828978164b6062560692980893816495f8246069210042f80a16c050b4028575702b00214c0309e0284d00c2580611c0308a018430141f82a0f805076018370141980a0c80505e0282d00c158060a40304e0182500c118060840503e0281b0140b80a04d8649806a40094a600e52007288069400063702f1a8078cc00c6200e2f007168038ac01c5201dae806d68036ac01b55015a700ad34014dc04a6a05d33002988034bc03a5d01d270129342549801a3e00d1eb085340729203945064a080e4e4092620492d7d094826494092420286a05c3300e1380509a0383e0141c80a0c8050620282d014148060940504200d60045b4002d800d47005a347b8ae0065501b2780693806c9a01a4c00748808b68005b0006d61ee6a003b4c065a400ed101b6800ed69006b08031b8018d40bc6904634003198018c400c610063002f178038b401c567c22900ad380569a00a6e00536826994014c405a4d035248169140d4820096604cb2bd8578032b401956074a902e5381b29a0d94c01ca501a524072900394605ca280e5101728406941034a00124f80727403936024990024b80125a0086a0043302e1380509a0b83e0141c80a0c8050620281d0140c80a0540502201b58781a800ed31e869003b44771a001292007488ac0640142401e111560a800a5e0052d002958014a4f224e00d25006919dc48404a3e0151d00a8d8054640095e04cac802548012a20092d01c94802494012420085d0042d002158050aaaa05405c1f00a0e405064028310141680a0a40504a0282101da200e9100b248a90540352a00a8d001248a8054024120071b1e08c0ef26c02d34016991dc4c000a5c0452a01a4a00b248a705404eb70035b4038da09c6900e32bcd184136dc03b6d01db6016da8136d205b6802db300ed94076c809b6205db0bc4d80016bc00b5a005ab002d481769c01b4a00da33b4d08074da04a6901d328129840547c02a3d004b70025b4012bc09959004a90025440b27a0693902c9a81a4c4050da028690143280a184010ba0085a0042b00a1554c0a80b83e0141e82e0b80505202822014108031b0118c805a4c0452402e9100b48003b4400e363a9180196d803b6801db2016d800b2d80696002d260031b8138d40ec6600631007178138ba00b6e759b53a4d98016c401b5e00dad006d58036a405b4e01da680ed3013694e8349065a4026d180768a03b4402da1026d040b68003a4d0252480e9140948202a3e0151e806568032b20195604ca88065180328a0993e02c9e8164f00d272059355e09901a4c4192600992e0549100a1a94a0cc0284d0142480a114050820a83e0141e82a0b80505202822014108225a0012c0d714c01ca20224f00d2700b9340349800a0600f0280095c044aa00e511ac278039340140c01e050036b80195c00e363951800b4d806a60720b600e5a0072c806960004ae022551a8278039340140c01e050036b8c625c5d92800e560072a80394401c9a02a1700f02801b400552702a9080b47ae123a7011b0168d4012bc009526c8a680e5280728cd114501ca20164f4072740393602c9a80e4d00325c0192d0142d2901581509c028420140e80a0699e02c02815 16 65535 7 127 11 2047 21 2097151
def cc_19_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xeec0efef32ea38b18b1e7cf92e319718808a443d10595a6b9a25cc02e6016d0cb3864fd422ea0ef50534918628b618246e0f85064302a101402070603800043002000002 0x24a6002db8156d520366005b1006d78036b401b5600da900ad380569a09a5d00d2d006958034aa04a4e025210168f40d47205a35035188025b81d2d40e966004b1006578132ba0494e054a681253007294039468f8a2842510092840493e0549e8124f015274069390349c02a4da3c26a109340249901a4c4092600192e00c96806178030a40284a0142482a118050820a8360141a80a07405032028150140880317c198b601c5700629802d7c096b610b57005a982ad3c0369601b47025a180297c0d4b606a570052981a93c0349601a47035218128fc0947c02a3b0351b8128cc094640095f004af01a56c0d2b406957044ab00254c012a40694f064a700652c032940194700ca301a50c0d2840293f0149f00a4ec052740693701c9b00a4cc052640492f024970124b4010be0285b0142b80214c0509e0c84e00c2580611c05086028420141f80a0ec0506e028330141780a0b405056028270141280a08c0503e0281d0140d80a0640502e028150140980a044014bc08a5a0452b0029480349c05a4d0251f00e8e80746c04a3202ca68065140927c04932024968064a40324a0192100c2480a1040505a028290141280a084018be0dc5b00e2b80314c016be00b5e02dad822d680b6ae05b56005a9802d480b69e05b4e00da5806d280368e01b4602da1c6cd08014be04a5b06d2b80294c1549e01a4b00d2381290c0b47e03a3d0151d80a8e40546e02a350151980a8c4012be0595b02cab80254c0b29e0194b00ca381650c0927e0493e0249e8124bc0925c0592b0149381248c092440085f0142d80a15c010a60284f00c2580611c050860283f0141e80a0ec05072028370141a80a0cc050620282f0141580a09c050460281f0140e80a06c0502e028150140980317c038b601c5700629802d7c0f6b607b57005a9806d3c0369c02b4d0052f81296c154ae00a5300d2780692c0348e01a4303d1f80e8f40947607a3a03d1b81e8d80746a01a33004af81256c0f2b40795707cab00254c0329e0794d00ca58065280328e0194600ca280650c0f27e0393d00c9d8064e80326e0193600c9a8064d0032660292f0149700a4b4010be0f85b07c2b80214c0309e0184b00c2380610c0f07e0783b03c1b81e0cc0905e0a82b0541381208c0903e0781b0640c81e05c09026078110062fcb916c038ae00c53005af812d6c216ae00b53055a7806d2c0368e04b430052f802978094b72d25a07d2bcb0958014a600a5205527cac9380349601a4a00d23806918094872a2420151f80a8f80547a0095f938adc8c55c012a72114f00ca580651e3a2860493f0849d8424dc092660492f1b0968424ae38252109278d09281248d082420085f0142d80a15c010a60284f8c82700612c0308e028430142100a0ec05074028390141ba740d8050660283101413a740980504a0281f0140d80a05c0502608c68006300369300d4811714c01ca400e5100d28000d6e006b680759401ac400c6600e32803178018ba00b6e005b502eda4116d000b66005b1002d84016c001b5e00dad006d58036a408b4e01da680ed301d6940bb4908da402ed180768a03b44045a102ed04116800aa690053080e9340949203a450252080a8f80547a0e969004b08265362c29209945074a08364f4172720b935064988021b4010d40086601432ac01900509a028490142280a1041507c0283d0541700a0a405044028210062f80316c118b200c5700629803144016be00b5d005ad802d5c076aa00b5301da7806d2c0368e0bb430052b802958074aa08a4f05d2700692c0349401a4700d2302290c1148400a3f0051f00a8ec0547400a370051b0028cc014640095f004ad822564012ae00953004a8bac53c0329601947730a182e4fc072760393705c998224bc0b25a0892b0349482249c0b24a089230349080217c010ba0085b0042b80a154010a60284f00c2580611c050860283f0141d8020dc050660282f014168020ac01052008270041280208c010420281f0140d80a05c0502600c5e0062d003158018a400b5e005ad002d58016a401b4e01da680e9340349201a4501d2080e8f40347201a3500d18ba85340329201945728a08164f40d272059350349880a13403092018450142080a0f4030720183500c18823160018a003a4c00d2001e130030800095c044aa3584f0072680281803c0a002d3c0169600b47005a180293c0149600a470052180e8fc0347603a3701d1980253c0129600947004a1c484fe22277101378789980e4bc072560392701c9180213c01096008470042180a0fc03076028370141980a0bc05056008270141180a07c050360281701409802d3c0169600b47005a180693c0b49601a4702d218028fc0147600a370051980e53c072960394701ca18024fc01276009370049980e4bc032560192701c9180a13c0509602847014218020fc01076008370041980a0bc03056018270141180a07c050360081701409802d3c0169600b47005a180293c0149600a470052180e8fc0347601a3701d1980253c0129600947004a181a4fc03276019370349980e4bc072560392701c9180213c01096008470042180a0fc03076018370141980a0bc05056008270141180a07c05036028170140980317c078bc00c5d00daf80ed78036ba01b5c01dad80ed64036ae01b5501da980ed4a266a30e350005a7802d2c0168e00b4301d2f80e978074ba00a4f0052580291c0148603a3f00d1d8068dc074660395f01caf0165761a2b80395b01cac80e55c072aa0395301ca901a546182a00094f004a580251c01286e913f00c9d8064ddc62660392f01c9580e49c072460285f01c2f00a1740109e0084b0042380210c0507e0183b00c1b80a0cc0505e0282b0041380a08c0503e0281b0140b80a04c018be01c5b00e2b80314c016be00b5e01dad80ed68076ae08b56005a9802d480369e01b4e01da680297c074b603a570052980693c0349601a4700d2180e8dc0746c03a35004af82e56c172ae0095300ca780652c0328e0194301c9f80e4f4072760693901c9b8164d4072660393101c9780e4ac0724e039230042f80a16c050b40285703c2b00214c0309e0184b00c2380610c0506e038360141a80a0bc0705c0282b00c1380a08c050440281f0140d80a05c05026ca24c03520006530032900394400ca00035b801ac400c6e05e3500f198018c401c5e01e2e80f170038b401c5600e2a807150076ba01b55015a700ad34014dc0ba6a05d33002988034bc03a5d00d270069340349801a3e0151d0068d80346401959710a8b2453407292039455e8a08264b612252099255b09080a1a80f0cc0285d00c2a80e1380509a0a84c01c1f00a0e40506402831014168060a40304a01821005b6022d90174b800a3c578320031b0018c000c5000536022960014a0c825c0351e4104e00b26900124709284108f00d4600195801ca80164d2046d000b6000dac00ed400769001b400351e3805400b258ff12003c1e0060c1fc2a90012c 17 131071 7 127 11 2047 21 2097151
def cc_19_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd763e7c7f1f3f8f80c584e2c030d138503c044e0006fd077d82bb86d315a499f218680e03752567a68c4f35e09a610cf084bb8230591604831023bc10c2016e003100003 0x63751d1aa8c8cc00c6200e2f00b174036bc01b5201da6812d240768a04b4100d2f0069480b49a06a4902d2281a9041347a0aa3a0551b0268d6844680096e054b503a598012c40195e054aecfc570032b40195600caa806550032a40794e054a681e5301529404949024a404a5181528a1294403ca1012504092800993e04c9e8324b81525a0286a99033006168030b201856014288061180308a0483e0141901a0b8050440481e0140e81e07005032028150140900a0440502004c5e0162c80b148058a202c5000dac806d440369c07b420452f01e974254b807a5503d290029380148401a3e0151e802578012ba0794e024a481e508092820a94001c9680e494130ba0885503c168360940d8bc02c590162900b144058a001b5900da8806d380f68408a5e03d2e84a9700f4aa07a52005270029080347c02a3d084ae8225540f25a0b9250042f0021740f09c0684903c2101a104190800582d02c12802db0016b93b16c03cb2002570112a80793c0949a032180016d800b5c055304e41b00f0c80085c0442a01e0f02506800b5c014aa4d4080016d800b5c03d344dc980014b808a5401d1e00e8d26802000a4c0052e0029326a2a00495003428002db0016b804a60034b04d0490090d0048600042e022152660980184403c1e04a0d0018be02c5e0062e806d7c036bc01b5d005ad806d5c036aa01b5303da9002d3c0169601b49005a3802d0c0168200a5f0052f002974014b800a5b00d2b806954014a600a52005278029380149a00a4c0052580291c0f48a00a43005210068fc0347c02a3d03caf81e56c0f2b20795703ca982a5440129e0094d004a580251e7a28a0094300c9f8064ec0326e0193303c9781e4b40f2560792705c9281e48c0f0be0785b03c2c81e15c0f0a60c8510042780213401096008479e02280210c0307e0183b00c1b8060cc0f05e0782d03c1581e09c1b04a078239d00fce006e6c02f320130062f80716c038ae00c53005af802d780f6b76435a07dabd8cd58016a600b5200da7806d380569a00a5fb112dd8495c014a601a4f00d2580691c0348607a3f8511e84a8eec047212a37af91a81e8ce544620095fae8add6855c012a60194f00ca580651c032860793f2989e84a4eeac27212937aa89a81e4cd122635112fa6895d2449e7c2460085f0142d80a168050af310560042980612c030940184900c23806118030860284100c1b8060d80306a0282f8c81700a0ac0504e028230141100a07d0603c0281b0140b80a04c050240493c0349c0424d0092600281803c0a0035b801ada01d65006b1003198038ca00c5e0062e812da4016c203b4d025a480ed140968200a6e005350129a4114d000a6600531002984014c001a5e00d2d006958034a408a4e055268229301549404a490252403a9181548a10a44045210129040948002a3e0151e83a5a4012c20994d978a48265141d2820a92d06494836494152420086d01432806178030a40284d0142480a114050820283a0141c82a0d8050620a8260141280317c018b608c590062b80314c018a200b5f005ae802d6c016ae04b55005a9812d3c0369601b47025a180295c014ac04a550252782a9380349601a4a00d238069180948604a420251f8128f80947a0095f004ad80255c012a60a94f00ca580651c152860493f0249d8124dc092660492f024968124ac0d2520492702c9281248c092420085f0042d80215c010a60284f03c2700612c0308e02843014210020fc050760283a0141b8120d805066028270241300a0940503e0281b0140b80a04c018be04c5e0062e806d7c036ba08b5b045ac806d5c036aa08b5307da8802d3c0169600b47005a180297c014ba02a5b0152c80295c014aa00a530052880293c0149604a490052380290c014820aa3f00d1d8068dc094660895f02cae82256c0d2b20895702caa82254c0d2a20094f004a580251c012872213f00c9d8064de402660492f05c9582e49c092460085f0042e80216c010b2028570142a80214c010a20084f0042680212c0108e028450042180a0fc1f07c0183b00c1b80a0cc050640082f0141580a0a80504e0b8260141180a07c05036028170140980317c038b601c5700629802d7c016bc0ab5b045ad02ad5c116ac00b53005a9006d3c0369c04b4d0052f81296c154ae00a5300d2780692c0349201a4700d218129040347e01a3d00d1d8068e40346e01a350151980a8c4012bf2915b920ab80254c0329e0194b00ca380650c1527e0593d0549d81a4e41526e059350549981a4c40925e0a92b0549381248c010be0285b0142b80214c0309e0284d00c2580611c0308a018430141f80a0f4030760183900c1b8060d4030660183100c1780a0ac0504e028230140f80a06c0502e028130062f80716c038ae00c53005af812d6c096ae00b5300da7806d2c0368e01b430052f802978094b604a5a0252b822958014a600a5200d278069380949a04a3f0251f0128f4012be0f95b07cab80254c0329e0194b00ca380650c0927e0493b0249b8124cc0925e0492d0249581a4a40924e0592502491812484010be0285b0142b80214c0309e0184b00c2380610c0307e0283b0141b80a0cc0504e048260141280a07c0503602817014098365300d2900a944034a0036930094900ca440252003b5a401ac200b6e005b5002d98016c52935e00dad006d581f6a402b4e015a68029b8014da09a65005310168f40d47205a3503518802598132cb2815e00cad0065581d2a40494e01ca500e518092840493e06c9e8124f01d274069390349c03e4d81b26a0d9340249901a4c4092600092e0049683e178050a40284a0142482e118050820b8360141a80a074050320281501408812d20076892525c00d2a0429300949010a440252000a1400f09802840025a20071b24a8c00ab6c02db4016d90216c00786c014300275b801ada01c6d04e348071964c8c203b6d025b480ed94096c209a6e07d368429b00b4d404a6902534016998134ca05a6404d31012984094c000a5e0052d002958014a52424e00d250069181f48402a3e0151e8025b8012da0095e04cac802548012a20592d034948164940d2420986e0143681e1b0050d2028650143100a184050c00085d0142a83e138050840283a0141c82e0d8050620b82601412832db00b6d008b6402db00031b8138d40ec6600631007178138ba03b4d025a480ed140968200a6e05535488998014c401a5e00d2d006958034a405a4e04d268169301349404a49025240269181548a0ca4402d210129040948002a3e0151e806568032b20195604ca88065180328a0493e024990164b40d2520592503490806178030a40284d0142480a114050820283a0141c82a0d8050620a8260141283e5b00d2d008964034b0002570112a80493c05c9a0125300d27006930 17 131071 7 127 11 2047 21 2097151
def cc_19_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d8346d02360117087b60bce19e700ef886427a75593a00980a4a831d500ea00700a36831350099024a05234389cfc4e00218b0e848740038041c00061002e0417000017 0x5b6022d90092780693806c9a0124c003ad200d61006370031a8018cc00c6200e2f00b1741769b5e34905da283ed04014dc00a6d04d328029880b49a06a4902d2281a904012cc0996500caf006568032ac0195203ca70325340f2980c94a034a481a5201f28c0c94506ca201e5080d282069400549f0324e82126c0a932004970024b4010d40086600c2d006164030ac0285100c230061141f07c028320341700a0880d03c0281d03c0e00a0640502a028120140880a040216d804b60ae1360129a00b4c804a6003c3600a18013adc00d6d00e368071a4038ca01c6104db703edb4256d805b6a03db4816da00b6cc09b6502db2026d880f6c207b60005af002d68016ac00b5200da700ad34214da09a6904d3282a9841747b5b23905d1a83e8c4012dc0096d004af026564012a40095102c9e81a4e40b26a0693104c3700a1b40f0d8028690143280a188050c2028600042e802168010ac028559e02a0061280309201846014208060d80306a0f82e01411026078050240096c044b20124f00d2700b934024980269b00d4c15816c01cb400e5900d2c00786c0143000317c038b601c5700629802d7eb26b757357005a9806d3c0369601b4700da180297c0d4b606a570052980693c0349c01a4b00d2380690c0348406a3f0351d81a8dc0d4660095f004af01a56c0d2b406957044ab00254c012a40194f00ca700652c032940194700ca300650c032840693f0249f01a4ec072740693701c9b01a4cc092640692f0349701a4b4010be0285b0142b80214c0309e0184b00c2380610c0507e0283b0141b80a0cc0505e0282d0141580a09c0504a0182300c0f806074050360281900c0b80605403026018110062f8031780b8b608c5a02e2b817158018a600c52005af806d6c036ae00b5300da7806d340369601b4900da3806d140368601b410052f83696c1b4ae00a5302d2780e9340b49604a4902d2380e9140b48604a4100d1f8068ec0346e01a33004af81656c0b2ae0095302ca78165380b29a0193f00c9f0064ec0326e0193300c990164bc0b2560592702c9180217c050b60285a0142b836158010a60184f00c27006134030980184b00c2480611c0308a028430142100a1040307e0183b00c1b8060cc0505e0282b0141380a08c0503e0581e0140e80606c0502e028150140980a048014d808a6403d26012922a848804a40034a4016510050500782407d360129a0114c804a600141401e090018dd5346aa9233003188038bc02c5d01da6812d240768a04b41005370269a81d4cc00a6200d2f006968034ac01a5203d270269340f49809a4a025248129202548c09a450952201e9080948204a400551f0268f4032bc0195202ca681a5240b28a069410549d0264e41326c0993104c93026494050d53a06600c2d006164030ac0285100c230061140907c028320141680a0a8050520282804c1300a0940f0480282104c0f00a0480969003b44004b60225900f29803948a80a200e500050300781407cb600e5a0112c8039600140c01e050018dd4f46aa7233003188038bc02c5d00daf006d480769a04b4901da2812d040b49a06a4902d2281a9041547c09a3d04d1a82a8c8012dc0c96a074b3002588032bc0195a00cab0065480f29c0c94d03ca60325280729203948094a3032514252880794201ca080e5001326c099350549702a4b4050d53806600c2d006164030ac0285100c230061141507c028320341700a0880503a0281a0140c80a0601902c0281503c0a00a0468a26003b4ca61a400ed100f6814412001db6022da0076c80fb60045ac002d428624000c6ea5a35529198018c401c5e0162e802db81d6d409b66005b1006d78036b401b5600da901ed380769a03b4c095a5026d242569009b4601da280ed100f68409b4103da000e9340949203a45025208268f81947a0594d034a48165140d2820993e04c9e8264b8132520a92204c90d08480050d53606600c2d006164030ac0285100c230061141307c0283d03c1e00a0e40506a028320141880a0c01505c0282204c0f00a0480969003b4403524016912884694115c00caa01e5300929148144024a050c8d01f2d804968044b2012580012b808954a00a60065128a47003a34005af510d6a866ac00b5200da700ad340349c01a4201d1e8268e40746a09a31054a68065141527a049390549a8124c41325c0a92d0142d4d0158030940184900c2300a1040306c0183504c1700a0880903c02812025a250516a808ac04b4d015a500ad180568a02b44025248129040d292069410142d4cc1580308c018450141d00a0e41506c028310241700a0880d03c02812 17 131071 7 127 11 2047 21 2097151
def cc_19_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20059002c4095e08af0057606b3115901ab825482aa2055100a8805440291234703a2c1d100e85073b0f9d40ce2126c0b310a832b36d597582934f39a014b04569e0056 0x6d717e35000e9717d2500071b17f46000edb004b600169b003a605f08d17a16c0021017a16c002570029545e453001944002140028180020500284000b141772400125000285000b58004b5001a941762340025b0049580125400286000a06168014012940069505051a001c645d11600ab6c01eda007b645ccd8008b58002d417226c0129817116c01a580008504cc1300783c00a0c00895401e51007814022550d514401e0500895415c510078140031400085000210001c6c5bd1816e36c012d816d26c01a9816c16c0125a0079640125800095c0225500085000a060078140025016a2500025400094001214002c500129000694000214000840012d8006a605a48d000960002540048680121800085c5a01500281c00b5b800d6d0071b547469007195b64616d516400c516d0db803b6d6c4db004b6900ed95b0362012d8404b60002d7410b556bcd39ab3426a09b805a6d68c9b006a69016995a026201a98406a6000297409a55678939992420268f40ba3a02e8d809a356288d18916e6185b58016c01e5a8049690125a0079665ec594079645e0588049610125800095e0025740095c002568009565d4554089540025497014e006528019465ac5080993e0264f40b92e02e4b40086e0021b40085e00a16400852002144008504c81380284200a0e80b83600a0a80d82600a0740281a00a0640281859c0580281501e0500281100317c02c5e00317401b5f006d7407b5b590d6401b57006d568b3539c0d4400b4f002d2e6f349002d1c00b43002d066925f99c97407a5b4b496407a5742c9566225398494400a4f00293400a4b00291e5d24500290e5823f0068ec01a378e88ce2f15f8a45740795b24456407957150556211538805440094f0025340094b00251e1514500250e0d13f0064ec0193779c4cdd612f7104adb812759848c0085f0021780085d00213c0084e00212c0284900210c008420021040084000a0fd3103e0060ec0183700a0cc0283200a0bc0282b00a0a8028272780980282300a07c0281b00a0680281700c0580281300317c00c5b00315c00c53002d5c00b5601ed5401b4f006d3807b4d00297c00a5b00295c00a5300693c01a4b00691c01a4301e8fc03a3d01e8ec04a3901e8dc03a3501e8cc04a3100257c0095b00255c0095300653c0194b00651c0194301e4fc0593d01e4ec0693901e4dc0593501e4cc0693154c4bd4f12b52c49d4712300217c0085b00215c0085300213c0184b00611c0184300a0dc0783600a0d40282f00a0ac0282700a08c0281f00a06c0281700a04c00c5f01f17800c5d002d7c00b5d006d6c01b59002d5c00b55002d4c00b51002d3c00b4b006d2400b47002d0c00b4102297c03a5d02296c04a5902295c03a5502294c04a5100293c00a4b00291c00a430068fc01a3b0068dc01a3302257c0595d02256c0695902255c0595502254c0695100253c0094b00251c009430064fc0193b0064dc019335484bd4e12b52849d4612300217c0085d00216c0085900615c0185500214c0085100213c0084d00212c0084700a114008430020fc0183b0060dc0183300a0bc0282b00a09c0282300a07c0281b00a05c028130075a400d610031b800c6a00319800c6200717802c5d002db800b6d02ad9400b6200ed3404b4900ed1404b410029980aa6500697801a5a00695801a5201e9380aa4d01e9300aa4a01292404a4803e9180aa4502e91007a4201290404a400028f800a3d036535591490365140f9410264b40c9290264940a9210021a8008660061680185900615802851006118018450120f8028320120b80282d01e0b00282900a0940282200a0840282003e0780281202b5b800d6d0071b401c6900719401c6103adb80fb6d04adb003b6a01eda403b6800ed980eb6500ed900eb6201ed8407b60002d7800b5a002d5800b52006d3802b4d0029b800a6d0029780aa5900294800a5100e8f404a3900e8d404a310265b40c9690265940c9610364f5571390364d40f93103a1b80286d01e1b00286900a1940286200a184028600021740085a002158028554f41500184a0061240184600a104018360060d40a82e00a0880f81e00a04800c5f00716c01c5700314c00b5f012d6c04b57002d4c01b4f006d3801b4b006d1c01b43006d0800a5f00297804a5b01296804a5702295800a5300294801a4f00693801a4b00692801a4700691801a4300690804a3f0128f804a3d00257d5e15b56c55c0095300653c0194b00651c019430124fc0493b0124dc049330124bc0492d0124ac0692901249c0592501248c0492100217c0285b00a15c0085300613c0184b00611c0184300a0fc0283d00a0ec0283700a0d4018330060bc0182d00a0ac0282900609c0182500608c0182100a07c0281b00a05c0281300317c00c5e00f16c08c5a00f15c03c5600314c00c52002d7c01b5b006d5c00b53006d3c01b4d006d2c01b49006d1c01b45006d0c01b4100297c03a5b00e95c00a5300e93c03a4e00e93401a3f0068f801a3b0068dc01a330068c80095f02e56c0b95700254c0394f0165340394b00e5240394700e5140394301a5040193f0064ec019370064cc0392f00e4ac0392700e48c0085f00a16c0285a00a15c0b85600214c0184f0061380184d0061300184b006124018470061140284300a108028410060fc0183b0060dc0183300a0bc0382e00a0b40182b00a09c0282500a08c0282200a07c0281b00a05c02813 17 131071 7 127 11 2047 22 4194303
def cc_19_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x912244090063c18e0608c8105f05790dd447405d005f557c05f017c05e055c757015032ba494625008c21d186c21b006811a006410160001 0xcb6c02db067c9b0094c009a3cc10b6012580010a19d14401d2600e930038d99c460cd9b6012d83344d806a6005d1a6045b0092c00194400c920021431e2419124001d1e6388c0092719813400dae6509400507002c5c01d2e0021700108002838ca1a4802d040149a02a45c991f6388c80129b77145c4096df44940109c0284900421002104010813503e0141900a0a80104c0281ab500b63c490036b991350005a06409731c4a00084001418630973104a0008400162f003174036bb4435900daae5cd472c69200b4104d2f00e974074b809a5901d2ae54948134a3922500052680e9141347d8d232c38ae812566f82aa04951004a6dd85141325d8b12d0042f0021740109c0284900421002104010813403e0141900a0a80704c0281ab480b0131b0058b000c50004280021300108003a4cc412000ed70096a005a5c01d2861c8d00f2a800b5c0141c006d300369800c5e0062d003158018a401b4dc29a4806d16e668203a4d0252480e914094838423ec1919016534072920594501ca0e084fb022640084d01424802114010837e234 14 16383 6 63 11 2047 21 2097151
def cc_19_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x95017d307b047a817805710e4c4a4808418d3b0d3689360135812c13270a23082300228122011c0c1b81198415091481140113811301099307840584008a0001 0x64c4837e8b200c51005ae80ed54014bc00a5d0052d002958054aa02a54005296f89380349401a46dd1210128f80747403a36025190025740b2aa0993e04c9c82e4c813263921300249681a4a40924a069210042f00a164010a400851004284dc138050840283a01c1b0020b405054028290041300209401048008210140d016058114a803a44c889801e0932024002a5401d1a6384c0092480082400e366f1180018a1bb26c03d3401e993744c000a5c0452a6344c0010a0028400141401e09005adc00d6d00e36d2d1a4038cbc2461e0a2c803144136dc03b6d01db601eda8136d207b6803db300ed94076c9c036204db0ef4d80016bc00b5d005ae002d68016ac03b55045aa002d481369c01b4a00da36e4d08074da04a6901d32812984014ba03a5504d1f02e8f40b2da0696902cb281a584012ba0595504c9f0264f41325c0992905c91026487142400086e00436802178050b200852004288021426c09c028420141e80a0e8050720283801c1b00a0d40f068028310141500e0980503405816005a801ed035c48004a30ce8a000e4c33024801830d69a800ed30096819c25002d2601a9032e46801958b78a85cc53009291b7144024a00071b0096c006a60cb11a0125a0092c17415c00caa02253023288028480140c01e050098d9aa26cd11300269300f2d007964044aa0021400f02805a3401d266ccd240768203a4e01d2680e9300b48a03a42cf91f66c8c8012b40095601ca36c8516e427d6e13201c9700e4b40503a0281501db66a49b3424c009a34024b401e590112a8079340042801e050156d803b60d313601a980134798416c024b00021435c28805a4c00e366b5183586d804b60d293601a980134698316c024b0006510032680085001da000e930112a80592403c0a01b1b3544d9a926004d2601e5a00f2c8089540042801e0500746803a4002d2600e9334e69205b4102d2700e9340749803a4502d216988fb4a4640095a004ab01651b4828b7113eb68990164b80b25a0281d0140a80e930112a80392403c0a0268d00f2680792400428688db3426c005a6c05d1a01a5a00f2c80895403c920021400f02803a40 16 65535 7 127 11 2047 21 2097151
def cc_19_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb681b00dad06a216a200a200a2009e87774f76816f0f6a8967865c965c805c80590756065600560056004620458145013e8d378e104f10000a8b060901890003 0x947001c6cefa3002adb00f6d007b64ef1b0022d60016a00596c064b00021400f0780283003d3401e990114a80596c0042801e090198b200c510052d0029581949c09a420351f01a8f4012ba02955064a701a508072740393604c9301a4941909c028420141680a094050340081600e36769183b24d804a60ec0b601a580010a002d6e006b68071b6a68d201c65f2a30f91164018a203b6d025b480ed94096c200b5d085aaf8c9b8134dbe026c03d350129a4094d007a6604d3281e990134c404a6102530002978014ba00a5c0052d002958134aa08a54005297749380349401a4604d217148f81347a0996e02cb68165b00d2d205965ee0b101a587b62c00095d02caa82653bae2840b93a04c9c8264d8132620992604c928021b8010da0085e0142c802148010a2008509d02700a108050740b8360141680a0a8050520282804c1300a0940f048028210140d01605807479d035001da6012d000d49005a44004b6022593902b801954e38a600e523aa288039400140c01e050038d80ab60e60b601e59011298119440142400a0600f02803b6c03cb401e590112a80085003c0a02b164018a200b5d015aa82ad380968404a3d02d1a802568012ac0a94e054a10124d81726a0492e0249682a138050840283a0041b00a0740502a01c6ce823073cdb0096c1ca16c01cb0002140078d802c580062800214001098008400062f003168018ac00c52e61ac802d440369bcb34900da2f1cd04014ba03a5501d268129240748a04a4105d1f7288c80b29a0494902ca28125041725c0b9220042680a1240108a008419c81f00a0c8050540382601da20124e0038d9c8460065b601eda00f6c9c7360045ac002d40074d80aa600042801e0f00506003b6c025b00169b00d4c009a34bd0b60125a00f2c804960004ae022550010a00281803c0a00b5b801ada01c6da7a34807197a88c3d34590062882edb8076da03b6c025b480ed97a46c404b61e89b0002d74076aa0bb4ee71a10169b40d4d205a6503530802974134aa0ba3e04d1e8268d417465cd16e05cb6f245b00f2d40396901cb401e598172ca0796405cb100e584072c00095e004ae802570012b40095605caa822550012a5c614e00ca5006518172840993604c9af144b81725a0086e00436802178050b200852004288021427009c028420141d00e0d8050540d8260140e80a068050320281805c0b00a0540f0280281100dac6f0d4007699c334801da26e8d000949003a44034a40165132e24001c6c03db46fcd800769803b44cb09000a1200507007834016b600e9b0014b802a54ca8980021b0010a002828004126504c00509000824 16 65535 7 127 11 2047 21 2097151
def cc_19_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x82037d897a86780578007702681e680064876480640160085f025a895a805a01598159805111500250004e04498920531f81180f138910861080108000a00001 0x7944006490008500071b1fe4600169b00696801e590089540064900085001e05006c6c00b16000c500021400084c00210001c5c01714001a5c006940079547e8d4004a4000317800c5a00315800c52006d6400b51006d3401b49006d1401b41002975f925500e93404a4900e91404a4100653401949016514019417604b99a12200213402849002114008410060f80183200a0a8a20260071b005c607dcdb00ab600169b001a607d45b0008407d45b00095c00a551f413c02e4d00085000a0600081400a061ea01400b581f245001a9400096c01a5600695000a180028187a405004a4001292001c6c7c118004b68350d91ef3547b89b004a6801e99004a6000297008a547b45b006960002140a003400a0a007824002171ea05400b141ea340002140008407ad18006a600025800095001a1a006860002171e905400a07002d6e0035b401c6e0071b401c6c0071a401c6583118801c6182118001c590031460636d02ada4e336502ad8400b5d80cd560126e0169b5ff26c01a9a405a657f498806a6101a98000a5d02695409a4d00692801a46006915d723e6648c9fc16e7ec5b5f816c01e5a80696901a5a0079667d8594079647cc5880696101a5800095e0025740095c002568009567c4554089540025480194e026535ec13e02e4e80b9365ac4c80192e0064b40086e0021b40085e00a16400852002144008500061380184200a0e89f03600a0a80d82600a0740281a00a064028187a00580281501e0500281100e4f004b4800ed1000a6c022991df25c006951de24c012921e6244012901da1500165300694000a0a0078240071b1e226c01e99008a4c0469100c96000a1200282801e09004c6c00b16000c500021400084c00210000c5e00316800c56003149e2359002d4401b4d784d2401b45778d0403a4d01292403a450129040095d0165540394d01a5240394501a5040993e7644c8099290264840084d00a124008450021053b03e00a0c80281a01605804b44 16 65535 7 127 11 2047 22 4194303
def cc_19_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xba23b608b404b381b380b282b201ab8d952d6bd368866409600860006000598d56862f4f2a892a802a802a011d991d01168d148414010d8d0c03080808000010 0x1c5e02314808b5e022d4801b4e016d3401a4987090403a3d00e8d40895e01a5640895201a5440c950016534019450024f4009350021780085d006138018490061080284100a1021f03e00a0e40283200a0c40283000a0a8ac02600a0680581600b58003b6800ed8003a6c0325400286001e0f00283086897003a440325400592400a1021a35001a5000694000b5821c460042db21b26c0169921925c01e9500c9508604a00592400a1800282801e09001b4f016d2c08b49006d1c08b43032d0408a4f01692c05a4702290c0ca3f0068ec01a370328cc0694f0225380694d01a4fc0193b0064dc0693301a4bc0692b01a49c0692300a13c0284b00a11c0084300a0fc0c83e0060ec0183700a0cc0283200a0bc0282b00a09c0282300207c0281b00a068008170020580081301f17c06c5e00b16c02c5900b15c02c5300b14802c5100b14001b5f016d6c08b59006d5c08b53878d4401b4f01ed2c01b47022d0c08a5f04297405a5b01695c08a5502294c08a4f01e92c07a4702290e1d23f0068ec01a3785c8cc0095f0025780095d01653c0894e01e52c0694900a51c08943022508069418585000593f0064ec019370264cc0592f0264ac0592702648c0285f0221780285b00a1640285700a14c0285200a1440285000213c0084e0021340283f4f00f80183b0060dc0283300a0c80282f00a0ac0282a00a09ca602600a08c0281f00a06c0281a00a05c0581600a04c05c6c00317002c540021400284800211003b5c016d600cb5400ed421123800e8d0069580165519f12000b58003b68016d800aa500165b00286001e0f002830844db004b608409b004a6801e99004a6000297008a540165b00c9600021400282801e09007b6801ed9008b580165b00085001e0f002d6e0035b401c6d0071a401c6500718401c590031461436e026db40cb6c01eda805b69016da007b66026d9407b64026d8805b61016d8000b5e002d6805b59022d6000b56002d4800b51002d4001b4e026d361326d02a9a4e926502a98400a5d84895409a3d83c8e40ba350268c40996e0165b40596c01a5a405965838588069610325800095d0165540194a00652401946026504019360064d40992e6784880086e0021b40085e00a1640085200214400850006138018420160f80283d01e0f00283900a0d40283200a0c40283000a0a8a502600a068058160071b20226c7f89800796801e5900895401e5100085001e0520a2400169360b24a82491805a457688f99c2320025740095a002559f21550225500594d01e52807946016514059447c04f96f1320064b80192d00a0740281a7ac0580281501e05003a4c01a96005a5466c8c00096c0225900395c01a5620715400e540039385b84c00281801e0500ab507e85700394400e4d00285000b5820546002ad4009a6c8105b0039647e4570079547bc4f00393400a1800281801e050089540164d00781401b1b001b6c808d800796801e5900895400214007814006d3801b4d006d1405b4201292404a410025680095601651a001450064f80593d7b44b96d12200a07402815 16 65535 7 127 11 2047 22 4194303
def cc_19_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x96c14b602570927097ee9bf601f212f7837905bc801db12ed807386b9c01c316bc4b588b2c4015912ac0152c69f14ce6246c8d31c918c04bb165d802c058cb2c02c60002 0x95c8f455002c508f4d00009500025023e460012d8000a60002940049680125800095c8f05500292c00b5b800d6d0071b801c6d0071b001c69007196574620071865346000716400c51944db803b6d93cdb004b6900ed964d362012d8404b60002d7410b5502ed3401b4a006d1801b459309ba4b26d9289b007a6a0129a404a6801e99a4826501e9924526201298404a6000297800a5d00297000a5a00295a4325502295000a520069380ba4d0068f801a3d8a85b40c9691545940c961002576171557384e5ab1310264b63f1290264956b1210021b80086d00217802859002148008510021400184e0061080283a02e0d80282d00a0a80282900a0a23b02600a0940782400a0840281a03005a3745800715001b5c01ad6001b54006d42021408e44e00593402315000b4401e11001c6c8dd18001b6c006da001b6401ad8000b5c022d500085000a0e00783401317003c585e915003c508c496003a548d4520059446a848008b64012d600bb5400a99003a5c0129600ba54012941a91308cc4a00592401e0d0008248c4db004b605e89b004a6800e99004a6000297008a540021400282801e09002d6e0035b407c6e0271b406c6c00317800c5a00b16402c5800315800c5200314400c50006db407b69006d9638361022d6400b51006d3636349006d1409b418d09b407a6901e9963226100297408a550269363024902e91409a4101e5a80796901e5a007966016594059640265840095d002568009560165540895401e518079450264fa011320264b9a81220021b80086d00217802859002148008510021400084e0021340084c00a12400845002108008410021000783e00a0c80282a01e0980281d0020680581600a05407814002d7800b5a002d5800b52006d3805b4d00e8f404a3900e8d404a31016534019450164f4019390064d4019310164b9a712200a0f40283900a0d402831016d7003b5802ad5003b5001296003a548b44e0059346984800595c012d6003b540029b008a6401697004a588ac95004a506944c00592c5b44800282801e09000c5f00317800c5b00316800c5700315800c5300314800b5f002d6c00b57002d4c01b4f006d3405b4b8b8d2401b47006d1405b43016d0400a5f00296c00a5700294c05a4f00e93405a4b01292405a4700e91405a430129062c23f0068ec01a378a88cc0095f00256c0095a00255c0095600254c05947016518059450164fc0593e0064ec019370164cdff1320164bc0592e0164ac0592701648da312200217c0085b00215c0085300213c0084d00a12c0284900211c0084500210c0084100a0fc0183b0060dc0283300a0bc0282b00a09c0282300a07c0281d00206c0281700a054028130235a000c60022991fe25001a92009a4400a5922515c0065500594c006520019440065000086001e1700084001e0900081402299006a58026951a223000a5900395c0125600995400e5422313c00e4d00782400205008c6400ad9008a6468490006a380268d0029640125300b9440124f0039380264d004930002180078440020d00782400205000b440071b225460006db001b68006d9005b60022d6000b500021400783c00a0c22336c012d8009a6c0129a003a6401298000a5c0229500085000a0a00782400b5b800d6d0071b407c690071962846102316400c5189cdb407b6901ed9626361002d7408b550269b407a6a01a9a406a6801e99807a6501e99000a5d00296800a5602295408a54838939fd2427708f9a023201e5b80996d0165b00095e0025740095c0025680095600a5540295400254a2414e006528019467cc50a2213e02e4e80b9365e04c80792e01e4b40086e0021b40085e00a164008520021440085001e1380284200a0e80783600a0b40282a01e0980282501e0900081d00a0680281900a060008160020540081400204400c5f00316c0cc5900315c00c5300314400b5f002d6c00b57002d4c0cb4f006d2c01b47032d0c00a5f00297400a5b00296800a5700295806a5585895000a5301a93c0ca4e00692c01a4701a90c06a4201a8fddb23e01a8ec06a3701a8cc06a3200257c0095e0025740095b002568009570025580295500a550009530025480694f0325380194b006528019470065180694301a5080693f0124f80693b00e4e80693700e4d8069330124c80692f01a4b80692d00217c0085b00215c0085300a13c0c84e00612c0184700a10c0284200a0fc0283b00a0dc0283300a0bc0282d00a0ac0282a00a09c0682600a0940402400208c0081f0020740281b00a0680281900205c008160020540081400204c0081102693002a3c 17 131071 7 127 11 2047 22 4194303
def cc_19_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xadad845381067e067e00778d504f4b894b804b804b013e993d033908390031102f832b0928062585169e16801307130012810e880d8209090900090008810011 0x6d3c03b4b022d2401b47022d0c0ab4101293c08a4e01293404a3f0068ec01a370128cc0894f00e52c0394702250c0a93f0064ec0193702a4cc0492f0124ac0492701248c0284f00a12c0284700210c0283f02a0f80183b0060dc0283300a0c80082f00a0ac0282a00209c0082600208c0281f00a06c0281700a04c07c5f01317802c5b00b16402c5700b14c02c5200b14402c50006d7c03b5b022d6401b57022d4e5f351006d3c07b4b006d1c08b4300297c00a5e00297403a4f02293807a4b01292402a4702290c08a420129065e24000e8fc01a3b0068dc10a3302257c0995d00e56c039570225540895302253c0794b01e51c089438484fc0193b0064de031330424bc0392b00e49c1092300a17c0885e00a16c0285900a15c0285300a1480285100a1400084f0021380084d00a0fd3d03e0060ec0183700a0cc0283200a0bc0282b00a0a80282700e0980282300a07c0281b00a068028170440580281300f1b000c5c00b1500085000a1200084401eda007b64022d6003a6c0021400783c00edb00ab608b49b006a609685b00696801e59006960002570089540021400281801e05002d6e0035b401c6d0071a401c6500718401c590031465c36e02adb40ab6c01eda803b6900eda007b6602ad9407b6402ed8803b6100ed8000b5e002d6803b59022d6000b56002d4800b51002d4001b4e02ed340ba6e00e9b403a6c0129a403a6596c98804a6102a98000a5d00e95401a4a00692401a4602e90401a360068d62c16d0325a45b1650325840095d8745540993d9644e40993502e4c40b9296bc4840086e0021b40085e00a16400852002144008500061380184200e0f80283d01e0f00283900a0d40283200a0c40283000a0a80382600a068100160071b25236c938d8007a6801e99008a5401e9100085001e0925514000ed365634a950d1803b4500297400a5a00295a4425502295003a4d01e92807a4600e91403a440068f801a3d7404e5ad1319084a56f12100a0b40282a8f80980282501e09008a5400e8d0078240131b001b6c948d8007a6801e99008a5400214007824006d3801b4d006d1403b4200296800a5600e91a502450068f803a3d01a524039419044a56e12100a0b40282501e91001a3400214001c6c93918003b6c0129a007a6402295001a34002140078240131b002c58003140008500021300084000717003c50006d7001b5001e95000c5e00316800c5600314801b59002d4401b4d006d2401b45006d0401a4d00692403a450069040095d8645540594d01a5240594501a505cf1296b04840084d00a124008450021040183e0060c80281a03c05801c6c00f18003b6c006d824726c9245b00c9600021024726c00297002a549184a00992400214002828002090028288f409002d6091114004b500029b004a580129400286000a0a23c02401252001c6c9091824136c012d8006a68158992182549005b00696801e59006960002570089540021400d02400a06007814 16 65535 7 127 11 2047 22 4194303
def cc_19_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa98554412a1034d86a6c05300e8c194581a2c05100e88014381a1414f62a28a6e956748039225c606dd8b6c05acb2d4f2c7e533a891d204de16698b222584b8c23040023 0x12d22823440029b002a6499497003a4ca044a27f12400a0a0008248dcd7006b4c9f0520059449d84d20b2509f093006a40006560079500165120a1400164f2771300231a000c6000716007c5001ad327a24c9e4902091500164f27513001e1300184063c492772309d84f27312463c480069389cc4d006a489d49100096c00a5922515c0165327413c9c84d00281800205000c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3807b4d00297c00a5b00295c00a5300693c01a4b00692401a4700690e53241a288fc03a3da208ec04a39a148dc03a359f88cc04a3100257c0095b00255c0095300653c0194b0065240194700650e081419f44fc0593d9ec4ec069399e04dc059359c44cc069317944bdd412b70849db612300217c0085b00215c0085300613c0284d00612c01847006114008430020fc0083d0060ec018390020dc008350020cc0083100a0bc0282b00a09c0282300a07c0281b00a05c0281300717c01c5e00717401c5b00715c01c5500714c08c52006d7c01b5e006d7401b5c006d6c01b57006d5402b5300ad4800b4f002d3800b4d02297c07a5b02296407a5702294c0aa5100693c01a4b00691c01a430228fc08a3d0228ec08a370428d408a3302257c0795b0225640795702254c0c95100653c0194b00651c019430224fc0893d0224ec089370264d4089337904bdd312b70449db512300217c0085e0021740184f0061380184b00611c018430061080183f00a0ec0283a00a0e40283800a0dc0883600a0cc0283100a0bc0282b00a0a8028272c00980282300a07c0281b00a06802817054058028139b116001c54006d7004b58006d5001b509489026e23800e8d008c54002d10078440071b26c460006db001b68006d9004b60002d7008b540021400283801e0d23526c01a9817a16c01a5a0059640125800095c0225500085000a0600781400b5b800d6d01f1b80bc6d0131b000c5e00316802c5900b16000c5600314800c5100314001b6d01eda401b659b4d8408b59002d4401b4d9acd2401b4502ed0407a6a01e9a407a6801e99803a6500e9900ba6100297400a5a00295803a5502295007a4601e9140ba3e9448ca3416d01e5a40796589c5840095d0225540994d9a85240994502e5040b9296d04840086e0021b40085e00a16400852002144008500021380084d00213002849002114008420021040084001e0f80283200a0b40082a00e0980282501e0900281a01e05800b5e002d6800b56002d4801b4e00ed3403a4d00691403a3d0068e401a350068c40593d01a4e40593501a4c4039296cc4840283d00a0e40283500a0c400c5f00317800c5b00316800c5700315800c5300314800b5f002d6c00b57002d4c01b4f006d3403b4b9a0d2401b47006d1403b4300ed0400a5f00296c00a5a00295c00a5600294c03a4700e91803a4500e8fc03a3e0068ec01a3700e8ce4f23200257c0095b00255c0095300e53c0394d00e52c0694900e51c0594500e50c0394184c4fc0193b0064de0613300e4bc0392b00e4a40392700e48db112100217c0085b00215c0085300213c0084d00a12c0284900211c0084500210c0084100a0fc0183b0060dc0283300a0bc0282d0020ac0282700a0940282300a07c0281b00a05c028130235a000c60022d924e350012d200bb4400a9926525c00695003a4c00692001a440069000086001e1700084001e0d000824002d1001c6c99518001b6c006da001b6400ed8008b58002d400085001e0f0028308cc9b006a6002e5b00696801659003960002570089540021400281801e05002d6e0035b401c6d01f1a401c6599918408c590031440bb6d01eda804b69012da007b6601ed9407b64002d7400b5a002d5808b55022d525b34e934d0807a6e02e9b403a6c00297800a5d00297000a5a00295802a5500a95000a5299093801a4a00691a4524201e8f807a3d8c85b40796901e59626161002574089557484e5b01310264b663129026495781210021b80086d00217802859002148008510021400784e00a1080283d00a0e80783600a0d4078340020b40282a00a0a402828002098008250020900082100a0680781600317c00c5b02b16400c5700314c00c51002d7c00b5d002d6c00b5a002d5c00b56012d565e354002d4c04b4f02ad3801b4b006d1c04b43012d0800a5f00297800a5d00296c00a5a00295c00a5600a95402a5400294c00a5201293c0aa4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0a94f00652c0194702a50c0493f0124edd11390124dc049330124c40492f0124b40492b01a4a404927016494049230124840085f00216c0085700214c0284f02a1380184b00611c0284300a1080283f00a0f40283b00a0e8028370120d8028352b40d0008330020bc0082d00a0ac0282a00a0a40082700209800825002090008230020840281f00a06c0281700a04c0ea4c00a8f001c5e02314808b5e022d4801b4e00ed3408a5e01296408a520129440aa5000e93401a450028f400a35006526051410164f4059350021780085d006138018490061080284100a1026003e00a0e40283200a0c40283000a0a80382600a06814016 17 131071 7 127 11 2047 22 4194303
def cc_19_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e9eb6a333517549a7e5cc0fe1596f6296b5fb1a818d00c3075f44a88e52342685320a70ee2c6c1610cb074203804160c0b0004c180e300700030100c18060002020002 0x317c01c5ba7d16801c5700715800c53002d7c00b5e02ad6c08b5a02ad5c08b56002d4c00b52006d3c01b4e012d3400a5f01296c0aa5700294c01a4f00692c01a4900691c01a4301290401a3f0068f401a3b0068e401a370068d404a330128c40095f01a56c0c95700254c0194f00652c0194900651c0194301a5040193f0064f40193b0064e4019370064d40693300e4c40492f01a4ac0a92700648c0085f00a16d7005700214c0184f4fc1340184b00611c0184500610c0a83f01e0f40283b00a0e40a83701e0d40283300a0c40482f00a0ac0a82700a08c0681f00a06c0c81700a04c00b4f006d2c01b47006d0c00a4f01292c04a4701290c01a3f0068ec01a370068cc0094f01a52c0694701a50c0193f0064ec019370064cc0492f0124ac0492700648c0884f00a12c0884700a10c0183f0060ec018370060cc0482f00a0ac0482700a08c0681f00a06c0681700a04c00b4f006d2c01b47002d0c00a4f01292c04a4700290c01a3f0068ec01a370068cc0094f01a52c0694700250c0193f0064ec019370064cc0492f0124ac0492700648c0084f01e12c0784700210c0183f0060ec018370060cc0482f00a0ac0482701208c0681f00a06c0681701a04c00c5f00716c01c5700314c00b5f012d6c04b57002d4c01b4f006d2c01b47006d0c00a5f01a96c06a5700294c01a4f00692c01a4700690c04a3f0128ec04a370068cc0095f0025780495d0025700495b0125680495702255804955a74550009530025480194f0065380494d0124fc0493e0124f40492f01a4b80492d00217c0285b5ac15c0085300613c0184b00611c018430120fc0283b0120dc0283301a0bc0282b01a09c0282301207c0481d00a06c0481a00a0640281801205c0481601e0569c01400a04c0281100317c0ac5b00715c00c53002d7c04b5b00ed5c00b5300ed3c01b4b006d1c04b4300297c00a5e01296c04a5a01295c08a5600294c00a5201293c0aa4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f01656c0595700254c0594f0165380194b00651c0594302a5080393b00e4e80593900e4dc039360124cc0493100e49c0392600e4940085f00a16c0985700214c0984f00612c0184700a10c0483f00a0ec0383700a0cc0482f0120b40282b00a0a40482701e0940282300a0840581f00a06c0581700a04c00c5f02b16c01c5700314c00b5f012d6c04b57002d4c04b4f02ad3801b4b006d1c04b43012d0800a5f01696c05a5700294c05a4f01693801a4b00691c05a4301a90804a370128d805a35a5c8d00095f01256c0495700254c0494f00652c0194701250c049370124d8009350024d00492f0164b80492d00217c0285b02615c0085302613c0184b00611c028430120fc0283b0120dc028330160bc0282b01609c0282301207c0281b01205c0281300317c0bc5b00715c00c53002d7c03b5b00ed5c00b5300ed3c03b4e006d2c01b4700ed0c0cb4200297c06a5b01695c00a5301693c01a4b00691c06a4300e8fc03a3e0168f403a3700e8d403a3300e8c80095f0025780395b00e56803957022558009530025480394f0325380194b006528019470065180394300e5080393700e4d80393500e4bc0492e00e4b40085f00a16c0b85700214c0c84f00612c0184700a10c0383f00a0ec0383700a0cc0682f00a0ac0582700a08c0381f00e0740281b00a0640381701e0540281300a04400b4f02ad2c01b47002d0c00a4f00e92c03a4700290c03a3f00e8f801a3b0068dc03a3302a8c80094f01252c0494700250c0493f0064ec019370124cc0392f00e4b80492d00213c0284b02611c008430260fc0183b0060dc0283300e0bc0282b00e09c0282301207c0281b01205c0281300317c0ac5b00715c00c53002d7c03b5b00ed5c00b5300ed3c03b4e006d2c01b4700ed0c04b4200297c03a5b00e95c00a5300e93c0aa4e00692c01a4700e90c03a4200e8dc03a3600e8d69723400257c0495b01255c0095301253c0194b00651c0494300e4fc0393e0124f40392700e498009250024900085f00a16c0b85700214c0a84f00612c0184700a10c0383f00a0ec0383700a0cc0382f00a0ac0382700a08c0481f00a06c0481700a04c09b4e02ad0800a5ea509697c2560029480aa4e00692801a4602a90809a3e00a8e802a3600a8c80194a0065180993e0124f40292e00a4b40285a5a41580184a0061180983e00a0c80482e00a0b40481e00a0640281200a046943440029b008a640024b002928002490009200025b002968002590009600225600095001e1b0028605a01500ac5e0131480ab5e01ad4804b4d012d2804b4601ad16953440029ba9326a5ec99800a6202a97801a5a0069580aa5201293802a4a00a91802a4200e8f802a3a00a8d802a320025b80496aa485980096202a5780195a006558049520125380494d01a4f80493d00a4b80292d00a4b00286a59c1980185a0061580484e00a1080683e00a0c80482e00a0b40481e00a0740481c00a0640281200a0440281000317800c520025780895a022558009520065380794d0124f80293a00a4d80293201a4b80292a00a4980292200a1680785600a1340184a006118018450120f80283201a0b80282200a0740181a006064018160060540181400604400c5f03f16c01c5700314c00b5f012d6c0fb57002d4c0ab4f006d2c01b47012d0c00a5f01a96c09a5700294c09a4f00692c01a4701a90c04a3f01a8ec09a3700a8cc0095f0025780795b0225680795701e558009530025480794f01e5380194b0065280194700651807943a405080493f0124f80293b00a4e80293700a4d80293300a4c80692f00e4b80292b00a4a80292700a4980292300a4880085f00a16c0285a00a15c0785600214c0284f00612c0184a00611c0184600a10c0283f0120f80283b00a0dc0283300a0c80282f01a0b80282b00a09c0282300a0880281f0120780281d00317ec945b00715c00c53002d7c04b5bb20d5c00b5302ad3ec734e006d2c01b47012d0ec534200297c06a5bb1095c00a5303293ec324e00692c01a4701a90ec12420128fe9923d01a8ee9623aafc8debd236aec8d6a823400257c0095e01256ea715aa8c55ea115600254c0095202a53e9e14e00652c0194a00651c0194601250e9b1420124fe9a13ea644f40692fa604ba9612d00217c0285b59815c008534f813c0184b00611c028430120fc0283b2c40dc0283301a0bc0282b05809c0282301207c8401d00a06c02819a4405e8f01500a04c028119b8db004b600069b001a6800e99001a6000297008a540021400182801e0923926c01a9800196c0065a0059640065800095c022550008500060600781400b5b800d6d0071b407c6a0071a407c6800719801c6500719000c5a00716408c5800315800c51006db801b6d006db000b5e002d6802b5900ad6000b56002d4800b51002d4001b4e01ed366d26d01e9a407a6599898400a5d02295401a4995c9040ba3da348e40ba359148c63816d01e5a4079658a05840095d022554019498305040993da304e4099357cc4c40086e0021b40085e00a16400852002144008500061380284d01e130018450021080083e0020f40083c0060e4008350020c8008310020c00282a01e0980281a01e05a6c35c012d328924800e91284234958d428934c012d0001a5801e94003a4495490003a3ca0c8c008c6800318001c5801f14004b4c95094003a3ca088c28714ca185000784c0061018f124a108f283130a004918f1200128e280234 17 131071 7 127 11 2047 22 4194303
def cc_19_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc955d522c0553c489e004b082324d062682c0c0e120603010474d7b5e91ad04d5826113b06058202c0816000aaea52e5275c332d019600c40e45b91a9082f4c17000017 0x2d3c0ab4b006d1c00b4300293c0ba4b02e91c00a4302a8fc01a3b0068dc0aa3300253c0394b00e51c0094300e4fc0193b0064dc0393300e4bc0392b0124a80392700e4980392300213c0284b02e11c0084302a0fc0183b0060dc028330420bc0282b04209c0282300e07c0281b00e05c0281300317c0ac5b00715c00c53002d7c03b5b00ed5c00b5300ed3c03b4e006d2c01b4700ed0c0ab4200297c00a5e00e96c04a5a00e95c03a5600294c00a5200e93c03a4e00692c01a4a00691c01a4600e90c04a4200e8fc03a3e00e8f40095f01256c0495700254c0494f00652c0194701250c0393f00e4f80493daf84f00392f00e4b80492d00217c0285b02e15c0085302a13c0184b00611c0284300e0fc0283b00e0dc0283300e0bc0482d00a0ac0282900e09c0382500a08c0282101207c0281b01205c02813002d3c0cb4b006d1c00b4300293c0da4b03691c00a430328fc01a3b0068dc0ca3300253c0594b01651c009430164fc0193b0064dc059330124bc0492b0124a80392700e4980392300213c0284b02611c008430260fc0183b0060dc028330260bc0282b02609c0282301607c0281b01605c0281300317c0cc5b00715c00c53002d7c05b5b00ed5c00b5300ed3c05b4e006d2c01b47016d0c0cb4200297c00a5e01696c06a5a01695c05a5600294c00a5201693c05a4e00692c01a4a00691c01a4601690c06a420128fc04a3e0128f40095f01256c0695700254c0694f00652c0194701250c0593f0164f80693daf04f00392f00e4b80392d00217c0285b02615c0085302613c0184b00611c028430160fc0283b00e0dc028330160bc0682d00a0ac0282901609c0582500a08c0282101207c0281b01a05c0281300317800c5d00715400c52002d5801b55002d3800b4d02e96400a5100693801a4200e8f40ba3900e8d40ba310125640095102a5340194502a4f40493902a4d40493102e4b80a92d002175960555100f402839ae80d402831002d3c01b4b006d1c00b4300293c03a4b00e91c00a430068fc01a3e00e8f40094f01252c0a94700250c0193f0064ec019370064cc0392700e4980a92500213c0284b02611c008430060fc0183b0060dc0183300e0bc0282b00e09c0282301207c0281b02605c0281300317800c52002d780bb5a00ed5800b52006d3803b4d00ed3001b4a006d1801b450029780ba5a02e95800a5200693803a4d0068f801a3d02a5340194500e4f80a93d02a4b40192900649401921006124028410260f40283900e0d4028310260b4028290260940282102e93000b5c002d4000b4000290009a4c006d2002b4000a10002820002d3c00b4e006d2c01b47002d0c00b4200293eb624bad491c00a430068fc01a3e00e8f40094f01252c0a94700250c0193f02a4f40193b0064dc019350064cc0a92f02a4b40192b00649c0192500648c0084f00a12d8d04700210c0183f0060ec018390060dc0183300a0c6b402f00a0aeb302700a08c0481f00a06c0a81700a04c00b5e02ed6803b56002d4803b4e006d2801b4602ad0800a5e02e9680ba560029480aa4e00692801a4602a9080095e0125680b9560025480a94e006528019460125080983d00a0e40383500a0c40982d00a0a40982500a0840481d00a0640981500a044019480064b001a3c0064f000b4f02ed2c01b47002d0c00a4f00e92c03a4700290c03a3f0068ec01a3700e8cc0094f02e52c0b94700250eb013f0064ec01937abc4cc0392f00e4b80492d00213c0284b02611c008430260fc0183b0060dc0283300e0bc0282b00e09c0282302607c0281b02605c0281300249000a4000a49002820002d3c0ab4b006d1c00b4300293ead24bab091c00a4302a8fc0aa3e0068ec01a3702a8cc0aa3200253c0494b01251c009430124fc0193b0064dc0493300e49c0392600e4940084f00a12d8b04700210c0a83f0060ec0183700a0ceab02f00a0aeaa02700a08c0481f00a06c0481700a04c00b4fae4d2c01b47002d0c00a4f02e92c03a4700290c03a3fae08f801a3b0068deb7233ac88c80094f01252ea614700250c0a93f0064ec019370124ceb112fab84baa912d00213c0284b62811c008435080fc0183b0060dc028330260bc0282b00e09c0282301207c0281ba5405c0281300317c00c5b02316400c5700314c00c51002d7c00b5b002d5c00b53012d3c01b4b006d1c04b4300297c00a5b00295c00a5301a93c01a4b00691c06a430128fc04a3b0128dc00a3300255c009560125540494f02a5380194b00652801947006518049430125080493f0124f80493d0124bc0692e0124b40085f00216c0085700214c0a84f00612c0184700a10c0483f00a0ec0483700a0cc0682f00a0ac0682700a08c0481f0120740281b00a0640481701e0540281300a04404c5e00317401b5d02ad6401b5502ad4400b4d006d1400a5d02e96400a550029440ba490029040aa3e02a8c80095e0025740094e012524009420025040193a0064d80b92e0124b6a505d00a1657c05500a1440084d5d8116a52340025b0029680025900096000a060078140135b800d6d0071b40ac690071940ac6100317401c55002db404b69002d9400b61012d6400b5102ad3804b420029b403a6900299400a6101a96400a5102a93806a420128f404a3a0128d806a35a988d00096e0025b40096c0025780095a01256404958002548009510025400a94e006528019460125080493e0124f40692e0124b6a406d00a1a57b06500a1840085d5d41540481d00a0669201500a04400c5d00316800c5600715400b5e002d7400b5a002d5801b55006d5000b52006d3808b4d01296400a510028f404a390028d400a3101a564009510024f4069390024d400931002174088550061240284101e0f40283901e0d40283100317c04c5e00317401b5f006d7408b5b022d6401b57006d5408b53a88d4400b4f002d3400b4b002d1c01b45002d0c00a5f00297404a5b01296400a5700295400a5300294400a4f00292c04a4900291c00a430029040aa3f0068ec01a370128cc0095f0025740695b00e56400957002554009530025440094f00252c0694900251c009430025040c93f0064ec0193701a4cc0492f01a4ac0b92700248c0885f01e1740285b00a1640885701e1540285300a1440084f0021340084b00211c0884500210c0e83f0060ec0183700a0cc0482f00a0ac0b82700a08c0681f00a06c0d81700a04c00c5e0031740ac5500314800b56006d5400b4d012d2800b46002d1400b4401296400a510128e404a3101a5640095101a4e406931002175740555040f6a0035 17 131071 7 127 11 2047 22 4194303
def cc_19_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb01f0cbfb8d4ed124af0aaa828a0b2e5fc6910de41858f81e3b858e01e0c587d4b9de2e6fef5a13d5df4d52ca538252ac7440d4ef4236aa4b54b26ad479c2194a43fcb082f80041 0x3b4c01ed2003b4403ad02ba12001e0f0028300035b800d6d00759400d6200319801c6500317800c5d002db800b6a02eda408b68002d9800b62002d8400b60006d7801b5a006d5801b52022d3803b4d00ed3011b4a02ed2411b4802ed1803b4500ed1008b4202ed0408b4002a9a400a6100e93404a4900e91404a4102e8f80ba3d0325a400961016534069490165140694102a4f80a93d02a4b80b92902a4880c921ae44800086d7041954b04d00a126de04500a1040f83d00a0e40b83500a0c400c5f00316c08c5900315c00c5300314400b5f002d7400b5b002d5c03b55002d4c03b4f006d2c01b4702ed0c00a5700295803a5502293c0ba4e00692c01a4a00691c01a4602290c08a420028fc00a3e00e8ec03a3a0028dc00a360028cc00a3200257c0095d00256c009570165540095301653c0194b00651c0d9430164fc0393b0024dc0b9330164bc0492d0024ac0092900249c0092500248c0092100217c0085b00a1640085700214c0085103a13c0184b00611c0284302e0fc0283b00e0dc028330220bc0782d00a0ac0282902209c0782500a08c0282102607c0281b01605c0281300317800c5a00315800c52002d7800b5a002d5800b52006d3803b4d00e93401a4900691403a4100e8f401a390068d401a3101653401949006514059410164f4019390064d40193100217408855026134018490061140284101e0f40283901e0d402831002d3c00b4b002d1c00b4300293c00a4b00291c00a4300e8fc01a3b00e8dc03a3300253c0094b00251c009430164fc0193b0164dc0593300e4bc0392b00249c0392300213c0084d00212c00847022114008430260fc0283b0260dc0283300e0bc0282b00e09c0282301607c0281b01605c02813002d3c00b4b002d1c00b4300693c07a4b00691c07a430028fc00a3b0028dc00a3300e53c0294b00e51c039430024fc0093b0024dc0093300e4bc0192b00649c0392301613c0284b01611c058430020fc0083b0020dc008330160bc0182b00609c0582300e07c0381b00205c0381300317c03c5e00317401b5f00ed7801b5d006d7003b5b00ed6401b57006d5403b5300ed4adb351b68d4000b4f002d2c00b47002d0c03a5f00e97803a5d00293c00a4b00291c00a4300e8fc01a3b0068dc03a3300e57c0395e0165740094f00252c0094700250c0593f0064ec019370164cc0392f00e4ac0092700e48c0385f00e1780785db641700285b00a1640385700e1540285300e1480285100a1400084f0021340084b00211c0884500210c0983f0060ec0183700a0cc0382f00a0ac0382700a08c0581f00a06c0581700a04c00c5f00716c01c5700314c00b5f002d7803b5b00ed6803b57022d5800b53002d4801b4f006d3803b4d00297c03a5b00e95c00a5300693c01a4b00691c01a4300e8dc03a3600e8d40095f01656c0595700254c0194f00652c0194700650c0393700e4d80593500e4bc0392e00e4ac0392900649c0392300e48805921ae04800085f00a16c0985700214c0184f00612c0184700610c0383f00e0f40283b00a0e40383701e0d40283300a0c40382f00a0ac0382700a08c0581f00a06c0581700a04c00d6e00358800c6e02f1a803c6600318801c5e00f17403c5c00716801c5600715401c5400ed7401b5500ed3803b4d032d3000a6e02e9a80ba6600298801a5e00e97401a4e00693401a4c0068f803a3a0068d801a320165740195500e5380594d02a5300393e00e4e4039320164c6b71300124b40192900649401921006164028510261340284900e114028410260b40282902609402821002db008b6402e97000a3cad850000c6c00318000c500029b008a58002942b513002697002a3cad05000283801e0d001b5800ad4002a3cacc5000285001e0b00282000317c00c5e00716c01c5700314c00c52002d7c0ab5b00ed5c00b53006d3c03b4d006d2c01b47006d1401b4300297c00a5eb5496c08a5ab5095c08a5600294c00a5200693c01a4e00e93401a3f0068f803a3b00e8e801a370068d801a330068c80095f03256c0595700254c0194f0165340194b00651c0194500650c0593f02a4f80393b0324e40193702a4cc0a9320324c6b21300164bc0492d0064ac0192900649c0192500648c0192100217c0285b6e415c0085300613c0184b0061240184700610c0284102a0fc0283b00e0dc02833b4c0bc0782d00a0ac02829b4809c0782500a08c0282102607c0281b01605c028130031b80bc6a00f19800c6200717801c5a00715801c5200ed7401b5a006d5801b55006d5003b4e00ed340cb4c0029b804a6a02e99800a6200697803a5d00e93804a4d03293001a3e0068f40394e0125340393e00e4e4039320124c4049300124b406929006494049210421340284900e114028410120b402829042094028210031b80dc6a01719800c6200717801c5a00715801c52016d3806b4d01697401a5a00695801a5500695005a4e0169340aa4c0168f805a3901a8c805a3101a8c00096e01a5a80d9660025880195e0165740594e01a5340a94c0124f80393a0064d8049320064b80192d026134028490161140284101a074028190260540281100317c0ac5b00715c00c53002d7c03b5b00ed5c00b5300ed3c03b4e006d2c01b4700ed0c0ab4200297c03a5b00e95c00a5300e93c01a4b00691c03a4300e8fc03a3e00e8f40095f01256c0495700254c0494f00652c0194701250c0393f0024f80093d0024f00392f00e4b80492da5c4b00085f00a16c0985700214c0984f00612c0184700a10c0383f00a0ec0383700a0cc0382f00a0ac0382700a08c0481f00a06c0481700a04c00c5f02f16c01c5700314c00b5f00ed6c03b57002d4c03b4f00ed3801b4b006d1c03b43032d0800a5f01696c05a5700294c05a4f00692c01a4701690c03a3f00e8f805a3d00257c0395b00e55c0095300e53c0194b00651c0394300e4fc0093e0024f40093c00e4bc0592e00e4b69712c00217c0285b02615c0085302613c0184b00611c0284300e0fc0283b00e0dc028330160bc0282b01609c0282300e07c0281b00e05c0281300317c0fc5b00715c00c53002d7c00b5e01ed6c07b5a01ed5c08b56002d4c00b5201ed3c09b4e006d2c01b4a006d1c01b4601ed0c07b4200297c0ba5b00e95c00a5300e93c01a4b00691c10a4300e8fc03a3d00a8ec02a3900a8dc02a3500a8cc02a3100257c0995b01655c0095301653c0194b00651c099430164fc0493d00a4ec0293900a4dc0293500a4cc029310164bc0392b00a49c0992300217c0085e00a16c0285700214c0085200a13c0784e00612c0184700a10c0284200a0dc0383600a0d40282f00a0ac0282a00a09c0382600a08c0281f00a06c0281a00a05c0581600a04c00c5fb7516c01c5700314c00b5f002d780bb5bb70d6803b57b60d5800b53002d4803b4fb5cd3801b4b006d2801b47006d1ad6343b44d0800a5f02e96c03a5700294c03a4f00692c01a47b4090c03a3fb348fa9823d00257c0d95b01655c0095301653c0194b00651ecf1430164fece13ea684f40592fb384b80392bb344a6bf123af448abb121aa04800085f00a16db805700214d4904f00612c0184700a10c0983fb300f40283b00a0e40383709c0d40283300a0c41082f00a0ac0382700a08c0981f00a06c0581700a04eba234a805700195403a5300494801e5100494000a060078140035b800d6d00759400d6200319801c6500317800c5d012da400b61006d7801b5200ed3404b4900ed1404b4101a9a400a6100697801a5201693406a4901691406a4102a8f40aa3a02a8d80ca35ae48d00096e0025a8049690225a000966002588009610025800195e02a5769f15c00656801956006554019540065480894e02a5340894c02a528049490125201194602a51411944022508049410125000a93e02a4f40b92e02a4b40086d6d41954704d00a126ca04500a1040a81d00a0640f81500a04403d6e0035b401c6d00f1a401c6502b18400b6e002db400b5e00ed6400b52002d4400b5000ed3804b420169b403a6900e99400a6102a9380aa420128f403a3a00e8d803a3500e8d00396e0125b40d96c0025780095a0025580095202a5380194a0065180494200e4f80493d00e4b80392d0421b40286900e19402861002174108550120f4038350120740281903e0540281100317c01c5b00715c00c53002d7c03b5b02ad5c00b53006d3c01b4e012d3400a5f01a96c0ca5700294c01a4f00693801a4b00691c01a4300690803a3f00e8f805a3dae08f001a3b02a8dc05a3500e8cc03a3200257c0495b02a55c0095300653c0194b006528019470065180194302a4dc0a93602a4d40392f00e4b80392d00217c0285b6bc15c0085300613c0184b00611c0184300e0fc0283b02a0dc0283301a0bc0282b03209c0282301207c0281b02a05c02813002d3c01b4b006d1c00b4300293c05a4b01691c00a430068fc01a3e0068ec01a370068cc01a3200253c0494b01251c009430064fc0193b0064dc019330124bc0592e0124b40084f00a12c0984700210c0183f0060ec018370060cc0582f00a0ac0582700a08c0481f00a06c0481700a04c00c5f00716c01c5700314c00b5f012d6c04b57002d4c01b4f006d3804b4d00297c06a5b03295c00a5300693c01a4e00692c01a4700690c01a420128fc04a3d0128ec04a3a0128dc04a360168d6c62340068cc0095f01256c0495700254c0194f0125340194b0065280194700651801945006510019430124fc0493d0064ec0193a0064dc019360064d4019340064cc0492f0324b80492d00217c0285b6ac15c0085300613c0184b00611c018430120fc0283b0120dc0283301a0bc0282b03209c0282301207c0281b01205c028130175b800d6d0071b405c690071940cc6100edb404b6900ed9400b61032d380cb420029b800a6d00297805a5900294800a5100294005a4e01a90805a3d01a8e805a360168d405a340165b80696d02e5b00095e002568009560025480c94e0065280194601a5080593e0164f40592e01a4b40986d00a1a40586500a1840085d0261540682d0160940681d00a0640981500a04400c5f00716c01c5700314c00b5f016d6c0cb57002d4c01b4f006d3806b4d00297c04a5b02a95c00a5300693c01a4e00692c01a4700690c01a420168fc05a3e00e8f6b823c0068ec0aa3700e8d404a330168c80095f01256c0a95700254c0194f00652c0194a00651c0194600650c0a9370324d80a9350124bc0592e0164b40085f00a16d9e05700214c0184f00612c0184700610c0583f00a0ec0983700a0cc0482f00a0ac0a82700a08c0481f00a06c0a81700a04c00b4f006d2c01b47002d0c00a4f00e92c03a4700290c01a3f0068f801a3b0068dc01a330068c80094f01252c0694700250c0193f0064ec019370064cc0392f00e4b80692d00213c0284b02e11c008430060fc0183b0060dc0183300e0bc0282b00e09c0282301207c0281b01a05c0281300317c01c5b00715c00c53002d7c04b5b02ad5c00b53006d3c01b4e006d2c01b47006d0c01b4200297c06a5b01a95c00a5300693c01a4e01a93404a3f01a8f406a3b00e8e806a3700e8d806a35b088d001a3300257c0495b01a55c0095300653c0694d00652c0194a00651c019460065140194400650c0493f02a4f80693d01a4bc0392d0064ac0192a00649c019260064940192400648c0085f00a16d9905700214c0184f00612c0184700610c0483f00a0ec0a83700a0cc0682f00a0ac0682700a08c0481f00a06c0681700a04c00b5e022d6808b56002d480ab4e006d2801b4602ad0800a5e01296803a5600294803a4e00692801a4601290803a3e00e8f404a3a00e8e403a3600e8d404a3200e8c40095e01a568059560025480594e0065280194601a5080393e00e4f40393a00e4e40393600e4d40393200e4c40392e0124b40392a00e4a40392600e4940392400e488049210124800783d00a0e40783500a0c40482d00a0a40382500a0840681d00a0640581500a04400c6e02f1a803c6600318803c5e00716801c5602b14800b6e012da803b66002d8803b5e006d6801b56012d4803b4e00ed3400a6e01a9a805a6600298805a5e00696801a5601a94803a4e01293403a3e0128f404a3c00e8e803a3900e8e00096e0125a80b9660025880a95e006568019560125480394e012536c014c00e4f80493d00e4b80392d0261340284900e114028410120f40283900e0d40283101a0b402829016094028210120740281902605402811 18 262143 7 127 11 2047 22 4194303
def cc_19_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4802cb0eb2c02ca02aaef682539732e59868e70216478128de9377a009e80078439e10078009c1bd6ce719b315eb055cbc4faf11e413d34ccc512ab0c9b1f1d9284f4e0974c004b 0x6d2801b460068e401a3101a56afe1560065380594d0064f80193d0064b80492201a076fc015bf04d00281000317c01c5b00715c00c53002d7c04b5b02ad5c00b53006d3c01b4b006d1c01b4300297c04a5b02a95c00a5300693c01a4b00692801a4700691801a430128fc06a3e01a8f40095f01a56eff15700254c0194f0065380594d0064fc0693b00e4e80a93700e4d80493302a49c0a926bf44940085f00a16dd705700214c0184f00612c0184700610c0483f00a0ec0a83700a0cc0482f00a0ac0982700a08c0681f00a06efb01700a04c00c5f03f16c01c5700314c00b5f012d6c0fb57002d4c0ab4f006d2c01b47012d0c00a5f00297807a5b02296807a5701e95800a5300294807a4f01e93801a4b00692801a4700691807a4302690804a3f0128f802a3b00a8e802a3700a8d802a3300a8c80095f02656c0595700254c0594f00652c0194702650c0293f0264ec059370124cc0292f00a4b40292b00a4a40592700e4940292300a4840085f00a16c0285a00a15c0785600214c0284f01e1380184b00611c0284300a1080283f0120f80283b00a0dc0283300a0c80282f0120b80282d00a07c0281b00a068028170160580281300317f0945b00715c00c53002d7c04b5bc1cd5c00b5302ad3c01b4b006d1c04b4300297c00a5e01296f0625a03695f0525600294c00a5202a93f0424e00692c01a4a00691c01a4601290f032420128fee123ea648f40095f03656c0595700254c0594fc085380194b00651f00143be850aea13bba44eae81390164dece1360124ce9913101649ece126b884940085f00a16dd605700214d5104f00612c0184700a10c0483f00a0ecb203700a0cc0482f0d80b40282b00a0a409827be40940282300a0840981f00a06c0581700a04c0096c0225900e94c00e5200794400e50000d6e0035b401d6500358800c6600719400c5e0031740ab69002d8401b5e006d4803b4d012d2403b45012d0406a6900298405a4d01a92405a4501a9040aa3e0328f40ba3502a8c80096e0025b40096c0025a80096602e594089640025880195e006568019560065480894e02e5340894c02e5280394900e5201194602e514119440225080394100e5000b93602e4d40a92e02a4b40086d74c1954f04d00a126f704500a1040b81d00a0640f81500a04400c5f00716c01c5700314c00b5f00ed6c03b57002d4c01b4f006d3803b4d00297c06a5b02e95c00a5300693c01a4b00691c01a4300e8fc03a3d00e8ec03a3a00e8dc03a360168d401a3300257c0395b00e55c0095300653c0394d00652c0194a00651c019460065140194300e4fc0393d0064ec0193a0064dc019360064d4019340064cc0392f02a4b80392d00217c0285b02e15c0085300613c0184b00611c0184300e0fc0283b00e0dc0283301a0bc0282b03209c0282300e07c0281b00e05c02813012d6803b56006d3803b4d006d1401b4200297808a5a02295800a5200693801a4a00691801a420068f801a3a0068e401a360068c801a3100e4f80193900e4c8049310124c00492d0064a4019250064840483d00e0d40782d00a0a40782500a08400c6e0131a803c6600318801c5e00f17403c5c00716801c5600715400b6e012da80bb66002d8801b5e00ed7401b4e006d3403a4e01293403a4500e90804a4101290004a3d0068e405a350128c40096e00e5a80b9660025880195e006568019560065480394600e5140493600e4d6f41340124b80392d0121340284900e114028410120f4028390420d40283100e0740281904205402811002d42f1134006d2801b4601296af125600693803a4d0068f801a3d0064e4019310064a4049210120b6ef025bbc4d00283000317c01c5b00715c00c53002d7c04b5bbc8d5c00b53006d3c01b4e00ed3400a5f01a96c0ca5700294c01a4f00692c01a4700690c04a3f0168f401a3b0328dc05a350128cc0095f00e56c0b95700254c0194f00652c0194a00651c0194600650c0c937bc04d80c9350124bc0492e0124b40085f00a16dce05700214c0184f00612c0184700610c0483f00a0eeee03700a0cc0682f00a0ac0c82700a08c0381f00a06c0c81700a04c00c5e00316800c5600314801b4d032d2401b45032d0400a4d01292400a450029040ba3e0328c8059590025440094d002524009450025040592d0164940085d0261540784d00a1240784500a10405d6e0035b401c6d0171a401c6503318400b6d012da403b65012d840bb4e032d0800a6e0029b400a5e01696400a5200294401a4a00691805a3e0168f405a3501a8c80596e01a5b6ec16c0025780095a002558009520325380194a006518069420164d8059350164b80692d0261b402869016194028610021740985501a07402819026054028110031b804c6a00f19800c6200f17801c5a00715804c52002db804b6a02ed9800b6202ad7801b5a006d5804b5200ed3804b4d0029b806a6a01699800a6201697801a5a00695806a5200e91803a4500e91003a4201290404a4000e8d803a350025b80396a02e5980096202a5780195a0065580395200e518039450124d803935b004d00492e00e4b40484d00a1240384500a1040483d00a0e40983500a0c40682d00a0a40582500a0840381d00a0640981500a04400c5f02b16c01c5700314c00b5f00ed6c03b57002d4c03b4f006d2c01b4700ed0c00a5f01296c04a5700294c04a4f00692c01a4701290c03a3f00e8f804a3d00257c0395b00e55c0095300e53c0a94e00652c0194700e50c0394200e4dc0393600e4d40392701249803925af84900085f00a16c0b85700214c0a84f00612c0184700a10c0383f00a0ec0383700a0cc0482f00a0ac0482700a08c0381f00a06c0381700a04c00c5f03316c01c5700314c00b5f012d6c05b57002d4c05b4f032d3801b4b006d1c04b43016d0800a5f01696c05a5700294c05a4f00692c01a4701690c03a3700e8d803a3500257c0395b01a55c0095301a53c0194b00651c039430164dc0593601a4d6bc1340124bc0492e0124b40085f00a16c0985700214c0984f00612c0184700a10c0483f00a0ec0583700a0cc0582f00a0ac0582700a08c0381f00a06c0681700a04c00c5f00316c00c5700314c00b5f002d6c00b57002d4c03b4f006d2c01b4700ed0c00a5f00296c00a5700294c06a4f00692c01a4701a90c03a3f0028ec03a3700e8cc009570025580395500e53c0c94e00652c0194a00651c0194600e50c0394200e4dc0393600e4d40392f01a4b80392d00217c0085b00215c0085303213c0184b00611c0284300e0fc0283b00e0dc0283301a0bc0282b01a09c0282300e07c0381d00a06c0281900e05c0781500a04c0281100317c03c5e00317401b5f006d7408b5b022d6401b57006d5408b5302ed4400b4f002d2c08b49002d1c00b43002d0400a5f00297400a5b00296403a5700e95400a5300294400a4f00293400a4b00291c03a4500290c03a3f0068ec01a3702e8cc0095f0025740695b01256400957002554009530025440094f00252c0694900251c009430025040c93f0064ec0193701a4cc0b92f0024ac0392701a48c0885f01e1740285b00a1640885701e1540285300a1440084f0021340084b00211c0884500210c0e83f0060ec0183700a0cc0b82f00a0ac0382700a08c0681f00a06c0d81700a04c00c5f00716c01c5700314c00b5f002d780cb5b022d680cb57022d5800b53002d4801b4f006d3803b4d00297c0aa5b00e95c00a5300693c03a4d00692c01a4700691401a4300e8fc03a3d0068ec01a390068dc01a350068cc01a3100257c0695b03255c0095300653c0194b0065240194700650c069410064fc0193d0064ec019390064dc0193501a4cc0493102a4bc0a92e0064ac0392701a48c0a92200217c0285b71815c0085300613c0184b00611c018430320fc0783d00a0ec028390320dc0783500a0cc0283102a0bc0282b00e09c0282301a07c0281b03205c0281300317c01c5b00715c00c53002d7c03b5b00ed5c00b53006d3c01b4b006d1c01b4300297c06a5b01a95c00a5300693c01a4b00691c01a4300e8fc03a3e0068ec03a3700e8cc03a3200257c0095e00e56c0395a00e55c0895600254c0095200653c0194e00e5340393700e4d80393500e4bc0692e00e4b40085f00a16c0b85700214c0184f00612c0184700610c0383f00a0ec0383700a0cc0682f00a0ac0682700a08c0381f00e0740281b00a0640381701e0540281300a04400c5e00314803b4d006d1400a5e02296808a5600294801a4e00e93401a3e0068e801a360068c80594d0065140393e0064e4039320164c40a9300124b401929006494019210061240284101e0b40282901e0940282100317c0bc5b00715c00c53002d7c00b5e00ed6c08b5a00ed5c03b56002d4c00b5200ed3c03b4e006d2c01b4a006d1c01b4600ed0ee334200297c03a5b00e95c00a5300e93c01a4b00691c03a4300e8fc03a3e00e8f40095f01656c0595700254c0594f00652c0194701650c0393f00e4f80493d00e4bc0392e00e4ac0392900e48c039220164869712000217c0285b02615c0085302613c0184b00611c0284300e0fc0783d00a0ec0283900e0dc0383500a0cc0283100e0bc0282b00e09c0282301607c0281b01605c0281300317c0ac5b00715c00c53002d7c04b5b00ed5c00b5300ed3c0ab4e006d2c01b47012d0c04b4200297c06a5b01695c00a5301693c0aa4e00692c01a4701a90c06a420128fc04a3d00e8ec03a3a00e8dc03a360168d69723400257c0095e01256c0495a01255c0895600254c0095201253c0a94e00652c0194a00651c0194601250c049420124fc0493e0124f40392f00e4b80392d00217c0285b71415c0085302a13c0184b00611c028430120fc0283b00e0dc0283301a0bc0282b01609c0282301207c0481d00a06c0281901205c0781500a04c0281100317c0fc5b00715c00c53002d7c0bb5b00ed5c00b5300ed3c01b4b006d1c10b4300297c06a5b02695c00a5302693c01a4b00691c06a430268fc02a3b00e8dc06a3300257c0095e01e56c0895a01e55c0795600254c0095201e53c0794e00652c0194a00651c0194601e50c1094200a4fc0293e00a4ec0293a00e4dc0393600a4cc0293201a4bc0492e00a4ac0292a00a49c0292600a48c0292200217c0285b00a1680285701e1580085300a13c0784e00612c0184700a10c0284200a0fc0283b00a0e80283700e0d80283300a0bc0682e00a0ac0282700a08c0282200a07c0381e00a07400c5fbd916c01c5700314c00b5f02ed6c03b57002d4c03b4fbd4d3801b4b006d1ef3343bb4d0800a5f01a96eeb25700294c0ca4f00692c01a4701a90eea23fba48fae823d00e8decd23501a8ce9623200257c0095e00e56ee715a02e55ee615600254c0095203253ee514e00652c0194a00651c0194600e50ee414200e4dee2136b344d40692fb844ba9612d00217c0285b71015c0085353413c0184b00611c028430420fc0283b00e0dc0283301a0bc0282b05c09c0282300e07c8701d00a06c0281904205ee001500a04c02811 18 262143 7 127 11 2047 22 4194303
def cc_19_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x82e020b808201e068381806020880409fb8b7e219db3b6bb65ab8669e21a30968c019e896642d7e365534d2f4b4b0190c403f870e5b1315049bd31cd4451c30b91c1ca3004dc0002 0x1c6c01718005a6c0069831e16cc741b0028600125300693801a4c00095cc6918000b6001a9800396801a5800095cc605500493c01b14000a50002db004b68002d9000b60022d6000b5000e9b00aa60c609500193001a4800494c00a5200294400a5000281801e05000c6ec7d1ab1c46600318801c5e00716801c5600714b1b36ac64d9801b5e006d4806b4e01ad3406a5d00696801a560069540aa4e0169340aa4c00692401a4500690801a410069000aa3e01a8e406a3201a8c406a300025b80696ac5c598009620065780695d02a5380694d0125300a93e00e4e80693900e4e00693201a4c4069300064b80192dc58134028493681140284147c0f4d003501a07402819c380540281100317c01c5b00715c00c53002d7c00b5e00ed6c08b5a00ed5c03b56002d4c00b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b4200297c03a5b02e96803a5700e95800a5300693c01a4e00692c01a4700690c01a4200e8fc03a3e00e8f40095f01a56c0b95700254c0194f00652c0194700650c0393f00e4f80493d0064ec019390064dc019350064cc019320064c40193000e4bc0392e00e4ac0392900649c0392300e48806921b084800085f00a16c0b85700214c0184f00612c0184700610c0383f01e0f40283b00a0e40383700e0d40283300a0c40382f0420b40282b00e09c0382500a08c0681f00a06c1081700a04c00a6c0229900092c00a4a0009240024831024c00e9100693c00a4d00492c00a4a00292400a4800096c00a5a000964002580089580025400786c00a181e9054c405200494000a4f00293800e4d0029303381100283801e0d001a4001a8c00494c00a5200294400a5000393802a4c00784c00a100cd03401ad7401b5a006d5801b55becd3806b420029bb1326a7d899800a6200697801a5a00695801a5202a93b1224a3689180aa420068f802a3a0068d801a320025b80696ac44598009620065780695dc3c5380694ac38518069420064f80193d00a4b80292d00a4b00286a7a01980185e0061480284a3301180683e00a0c80682e00a0b40681e00a0740681c00a0640281200a0440281000317c01c5b00715c00c53002d7c0fb5b03ed5c00b53006d3c01b4b006d1c01b4300297c06a5b02695c00a5300693c01a4b00691c01a430268fc06a3b0268dc06a3300257c0095e01e56c0895a01e55c0795600254c0095200653c0194e00652c0194a00651c0194600650c0194201e4fc0493e01e4ec0393a01e4dc0393601e4cc049320064bc0192e00a4ac0292a00649c0192600648c0192200217c0285b00a1680285701e1580085300613c0184e00612c0184700610c0184200a0fc0283b00a0e80283701e0d80283300a0bc0682e00a0ac0182700a08c0282200a07c0681e00a07400c5f00716c01c5700314c00b5fd20d6f38357002d4c01b4f006d2c01b47006d0c00a5f01a96f3625700294c01a4fcb893401a4b00692801a4700691801a45c008fefa23e01a8eecf23701a8cec123200257c0095e01a56f3515acc055f2f15600254c0095200653c0194ecb85372613fc804f80693bb904eb15137c504d806933a6c4c80192f0064b80192d00217c0285b79c15c0085300613c0184b00611c018434740fc0283b32c0dc0283301a0bc0282b06409c0282301a07c8901d00a06c02819c3405f0c01500a04c028110029b008a6403a93004a4801e91004a400035b800d6d00759400d6200319801c6500317800c5d012da400b6100ed3404b4900ed1404b410029b800a6d0029b000a6a0029980aa6502299000a6200697801a5a00695801a520229380aa4d0229300aa4a01292404a480469180aa4504691008a4201290404a4002a8f80aa3d0325a40096100657801952016534069490165140694102a4e80c93902a4d80a93102a4980b9250021b5e406554c13402849c281140284102a0b40282903e0940282100317800c5a00315800c52006d340ab49006d140ab4100e96400a5100293400a4900291400a41002534039490025140094102a4f80a93200e4a8039260021741085501e1340284901e1140284100f5b800d6d0071b403c690071940ac61002db800b6d002d7803b59002d4800b51006d2801b4600e9b804a6dc209b000a5e00296800a560029480aa4e00692801a4601290803a3e0128f40096d00e5a40396501a5840a94e02a5080393a00e4e4039360124c40392600e4941086d00a1a40386500a1840085d0421540482d00a0a40f82500a08400c5f00316c00c5700314c00b5f002d6c00b57002d4c04b4f006d2c01b47012d0c00a5700295804a5501293c0aa4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0594f00652c0194701650c0093f0124ec049370124cc049270124980592500217c0085b00215c0085302613c0184b00611c028430120fc0283b0120dc028330120bc0482d00a0ac0282901209c0782500a08c0282101607c0281b01605c0281300317c04c5e00317401b5f006d7408b5b022d6401b57006d5408b53036d4400b4f002d2c08b49002d1c00b43002d0400a5f00297404a5b01296400a5700295400a5300294400a4f00292c04a4900291c00a430029040aa3f0068ec01a370128cc0095f0025740095b0025640595700e554009530025440094f0025340094b00251c0594500250c0593f0064ec019370364cc0092f02e4ac0592701248c0885f01e1740285b00a1640885701e1540285300a1440084f0021340084b00211c0884500210c0e83f0060ec0183700a0cc0482f00a0ac0b82700a08c0981f00a06c0581700a04c00c5f00716c01c5700314c00b5f002d780ab5b022d680ab57022d5800b53002d4801b4f006d3804b4d00297c04a5b02a95c00a5300693c01a4b00692401a4700690c04a410068fc01a3d0068ec01a390068dc01a350128cc04a3100257c0c95b01655c0095300653c0594d00652c01947006514019430164fc0393d0064ec019390064dc019350064cc019310064bc0a92b0324a40592701248c0a92100217c0285b77415c0085300613c0184b00611c0184302a0fc0783d00a0ec0283902a0dc0783500a0cc028310120bc0282b02a09c0282302607c0281b01605c0281300317c01c5b00715c00c53002d7c04b5b012d5c00b53006d3c01b4b006d1c01b4300297c00a5e01296c04a5a01295c08a5600294c00a5200693c01a4e01293404a3f0128f804a3d00257c0595b01655c0095300653c0194b00651c019430064fc0493b0164e4049370124cc0493101249c049260164940085f00a16c0985700214c0184f00612c0184700610c0483f00a0ec0483700a0cc0482f0120b40282b00a0a40482701e0940282300a0840581f00a06c0581700a04c00c5f00716c01c5700314c00b5f016d6c05b57002d4c01b4f006d3805b4d00297c04a5b02a95c00a5300693c01a4b00691c01a430168fc03a3d0128ec05a3a0168dc05a3600e8d401a3300257c0495b01655c0095300653c0594d00652c0194a00651c01946006514019430164fc0393d0064ec0193a0064dc019360064d4019340064cc0492f02a4b80592d00217c0285b02615c0085300613c0184b00611c018430160fc0283b0160dc028330120bc0282b02609c0282301207c0281b01605c02813002d7808b5a022d5800b52006d3801b4a006d1801b4200e8f401a390068d401a3101a568059560065380594d006514019420064f80193d0064e4019350064c8019310064b8059290124880592101a4800783d00a0e40783500a0c40681d01605400b6e016da80db66002d8801b5e006d6801b56006d4806b4e016d3400a6e01a9a805a6600298801a5e01697405a5c00696801a5600695406a4a01692405a4601290805a4101a90005a360168d40096e01a5a80d9660025880195e0165740194e00e528039460125080593601a4d7011340064b80192d0160f4028390260d40283101a0b4028290160940282101a0740281902605402811002542fe124 18 262143 7 127 11 2047 22 4194303
def cc_19_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa74453016930b3e969d83cd82a24910e087b57b5905a410d200670432c19606c86d3345e1a004c90e5f8a2fc017a08b412550a1bdd8de006f002f9017c00b21806a60006 0x1c6ccfd18005a6c00e5a0039640225500393400649006d6c01317000c5000297000a500071b005c600069b001a6000e59000c5d00316400c5500314401b5d006d6401b55006d4400a5d01296400a550029440195d006564039550065440785d00a1640785500a1440084d8101171e16c002570049540124f00093400a0600f81401e5b00696803a5900696000257008954c904f00393401e0700281002b5b800d6d0071b801c6d0071b001c690071974746200718744460002db800b6d002d780ab59002d4800b51d089b805a6dd009b006a690169973e26201a98406a6003693401a4a00691801a4502a8f80aa32cf45bb3c16dcec5b00396a01a5a40396800e59b1c16500e5933a16201a584069600025780095d0025700095a00255b32155022550009520065380d94d0124fb2c13dc8c4f00393a00e4db1913500e4d0049320064b80192dce41b40286938c194028610021760305503e0740281903e0540281101296000a5400e5700495804655003950c884f0039340175b800d6d0071b401c6900719400c61cdcdb405b69016d940ab610029b800a6d00297805a5900294800a5101693401a4a00691801a450168f806a320165b80696d0465b00095e002568009560025480194e0165372113e01a4e80b93601a4c80192e0064b40986d00a1a40586500a1840085d0261540681d00a0640981500a04400c5f00316c00c5700314c00b5f002d6c00b57002d4c01b4f006d2c01b47006d0c00a5f00296c00a5700294c01a4f00692c01a4700290c06a3f01a8ec06a3701a8cc009570025580695500653c0194e01a5340693f0124f80693b00e4e80693700e4d8069330124c80692f01a4b80692d00217c0085b00215c0085300613c0184b00611c0184303a0fc0283b03a0dc0283301a0bc0282b01a09c0282301a07c0681d00a06c0281901a05c0781500a04c0281101a96000a540025700495800255000950ca84f00393401b5833346001a9800696801a5800095cca44f3181340025b0029680025900096000a0600781401b5b800d6d0031b401c6900319400c6100716400c51cd0db40ab69c70d940ab61002d77323550029b401a6900299400a6101a96400a5101a93401a4a00691801a45bfc8f806a320025b80096d0025b00095e0025680695901a56000952002544009500065380694dca04f80693ac5c4d8069320064b80192dcc41b4028697d819402861002175f105501a07402819c440540281100317c06c5e00317400b5f002d7401b5b006d6400b57002d5400b53002d4400b4f002d2c01b49002d1c00b43002d0408a5f00e97408a5b01296408a5700e95408a5301294400a4f00293400a4b00291c08a4500290c01a3f0068ec01a370068cc0095f0025740195b00656400957002554009530025440094f00252c0694900251c009430025040193f0064ec019370024cc0d92f01a4ac0d92701a48c0885f01e1740285b00a1640885701e1540285300a1440084f0021340084b00211c0884500210c0183f0060ec018370060cc0e82f00a0ac0e82700a08c0681f00a06c0d81700a04c00c5f01716c05c5700314c00b5f036d6c0db57002d4c05b4f016d2c05b47016d0c00a5f01696c05a5700294c01a4700691801a450168fc05a3e0168ec05a370168cc06a3200257c0695b01a55c0095300651c019460025140094401a4fc0693b01a4dc069330064bc0192e0064b40085f00a16c0985700214c0584f00a12c0584700a10c0983f00a0ec0983700a0cc0582f00a0ac0582700a08c0681f00a06c0681700a04c03934cb518006a6001a5a0069600025732915400e4d001c6c03718005a6c01a9800096c0025a0039640025800095c02255004c5001a5432a36c012d83293540029b000a6800e99000a6000297008a54006d6009b500168f006a3000a4f00293800e4d00293000a0600781402b1ab2c46600717801c52002db80ab6acacd9800b62006d7801b5a006d5801b5201ad3806b4d01a97401a5a00695801a5500693806a4901290806a4101a90001a3e0068f401a3c0068e405a350068c801a310068c00096e01a5ab281660025880195e01a5740694a01a5240694802a5180494201a5040494002a4d80693500e4d00192e0064b40a84d3601140a83d00a0e72703500a0c40681d00a0670f01500a04404c5e00317401b59006d472525e01297400a4e01292400a420029040695901a5472405d3501540084d7bc1172236c012d8011a6c0129a003a6401298000c5f00716c01c5700314c00b5f012d6c04b5a012d5f23356002d4c01b4f006d3801b4b006d1c01b43006d0800a5f00297804a5b01296804a5702295800a5300294801a4f00693801a4b00692801a4700691801a4300690804a3f0128f804a3d00257c0695bc8455c0095300653c0194b00651c019430064fc0493b01a4e4049370124cc049310064bc0192d0064ac0192901249c0392500648c0192100217c0285b7b015c0085300613c0184b00611c018430120fc0483d00a0ec048373480d4028330120bc0482d00a0ac0282901209c0782500a08c0282101a07c0281b06805c028130025b0089640124f0009380024d000930 17 131071 7 127 11 2047 22 4194303
def cc_19_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x81e21e3c8712f9c18670601bc8a64d4d6dcb52d1523cf4861105b841405038340218e2bc2ed3c91541a73c444b10e043f88086f01d09074001c8103a700d820281c0a00004480002 0x360460012d8000a600125a0049600025735f15401a4b00cd6e0035b401c6e0071b401c6c0071a401c65de118801c61dd51837336e00edb77136c012da403b65dbcd8804b61012d800bb4d006d2801b46006d176e26edb49b76c26c0169a804a690129a005a66da899405a64da098804a6101298000a5e00297400a5c00296800a56d9895408a5400294801a4e02e93401a3e0068f40096e0025b40095e032564009520025440c9390324c40592dd8c4a806929d844a35e1260164940592401a4875906d00a1a45506500a1840085d85c1540f82d00a0a40f82500a08401c5f01716c05c5900715c05c5303314405b5f016d6c05b57016d4c0cb4f006d2c01b47032d0c00a5f00297800a5d01693c01a4b00691c05a430168fc05a3b0168dc05a3300257c0095e0025740095c01a53c0194b00651c0694301a4fc0693b01a4dc069330024bc0092e0024b40585f00a16c0585700a14c0984f00612c0184700a10c0983f00a0ec0983700a0cc0582f00a0ac0582700a08c0681f01a0740281b01a05c0981500a04c07b6c00eda009b6400ed800283801e0d007a6c0129a009a6401298000a5c0229535a1280164900782c00a08000c5f00317400c5b00316400c5700315400c5300314401b5f006d7407b5b026d6401b57006d5407b5301ed4400b4f002d2c00b47002d0c07a5f00e97407a5b01296407a5700e95407a5301294400a4f00292c00a4700290f5b23f0068ec01a37d648cc0095f0025740295b00a56400957002554009530025440094f00252c0094700250c0593f0064ec019370264cc0592f0264ac0592702648c028570161580285500213c0084b002128008470021180084300a0fc0783e0060ec0183700a0cc0283200a0bc0782e00a0ac0282700a08c0282200207c0281b00a068028170160580281300317f5c45e00317401b5f006d7405b5bd58d6401b57006d5795353e20d4400b4f002d2c00b47002d0f8325fe0497405a5bc1896405a57b609577d253df094400a4f00292c00a4700290f7923f0068ec01a37d748cc0095f0025780095d00253c0094e00252f5c14900250c009420025040593f0064ec01937cd84cc0592fbac4ac05927b1048c0985fd601740285b00a164058571501540285300a1440084f0021340084b00211e1504500210d5a03f0060ec0183700a0cd2302f00a0acec02700a08c0981f00a06c0581700a04c00c5f00316c00c5700314c00b57002d5805b55006d3c01b4e016d3400a5f00296c00a5700294c01a4f00692c01a4700690c05a3f00e8f405a3b0128e405a3700e8d405a330128c40095f00256c0595900255c009530025440094f00652c0194700650c059370164d8059350164bc0592b01649c0592300217c0085d00216c008570221540085300613c0184b00611c018430160fc0583d00a0ec028390160dc0783500a0cc028310260bc0282b02609c0282301607c0281b01605c0281300317c05c5e00317400b5f002d7401b5b006d6400b57002d5400b53002d4400b4f002d2c01b49002d1c00b43002d0408a5f00e97408a5b01296408a5700e95408a5301294400a4f00292c00a4700290c01a3f0068ec01a370068cc0095f0025740095b00256401957006554009530025440094f0025340094b00251c0594500250c0093f0064ec019370064cc0592f0324ac0592703248c0885f01e1740285b00a1640885701e1540285300a1440084f00212c0084700210c0183f0060ec018370060cc0e82f00a0ac0e82700a08c0981f00a06c0581700a04c05a4c03292007a4401690001d6900358400c6e0031a800c6600318801c5e03717400b6e002db40ab65002d8803b4d012d2403b45012d0400a6602a99401a5e00696801a5600694805a4e02a93405a4c02a92804a490129200ca4602a9140ba4401690804a4101290000a3e0028f40195a00656401956036544019460065140493e0124c80592d01a4a40592501a4840d84d00a1240f84500a1040a82d00a0a75402500a08405c6c00eda003b640165b007b6c016da00cb64016d800283801e0d00ad6e0035b401c6d0071a401c650071875236e032db40cb6c00eda805b6900eda003b66032d9403b64036d8805b61016d8000b5e002d6800b56002d4801b4e036d3400a6e0029b400a5e02a96400a5200294403a3d0128e403a350128c40d96e0165b40596c01a5a405965d44588069610325800194a00652401946036504019360064d40a92e02a48b5006d00a1a4e906500a1840085d8481540d83d00a0e40f83500a0c400c5f00716c01c5700314c00b5f012d6c04b57002d4c01b4f006d3801b4b006d1c01b43006d0800a5f00297804a5b01296804a5702295800a5300294801a4f00693801a4b00692801a4700691801a4300690804a3f0128f804a3d00257c0c95b01655c0095300653c0194b00651c019430124fc0493d0124ec049370164d4019330064bc0192d0124ac0392900649c0192500648c0192100217c0285b83c15c0085300613c0184b00611c018430120fc0283b0120dc028330120bc0482d00a0ac0282901209c0782500a08c0282102607c0281b01605c0281300317c00c5e00f16c08c5a00f15c03c5600314c00c52002d7c01b5b006d5c00b53006d3c01b4d006d2c01b49006d1c01b45006d0c01b4100297c03a5b00e95c00a5300e93c03a4e00e93401a3f0068f801a3b0068dc01a330068c80095f02e56c0595700254c0194f0065380194d0065300194b006524019470065140394300e508049410064fc0193b0064dc0193300e4bc0392e0164b40192b00e49c0392500e48c0392200217c0285b02e15c0085300e13c0784d00a12c0284900e11c0384500a10c028410060fc0183b0060dc0183300e0bc0282b00e09c0282302607c0281b01605c0281300317c01c5b00715c00c53002d7c00b5e01ed6c08b5a01ed5c07b56002d4c00b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b4200297c0fa5b03e95c00a5300693c01a4b00691c01a4301e8fc03a3d01e8ec04a3901e8dc03a3501e8cc04a3100257c0995b01655c0095300653c0194b00651c019430064fc0193d0064ec019390064dc0193500a4cc029310164bc0992b01649c0992300217c0285b00a15c0085300613c0184e00612c0184700610c0184200a0fc0583e00a0f40282f00a0ac0282700a08c0181f00a06c0281a00a05c0581600a04c00c5f00716c01c5700314c00b5f002d7805b5bd58d680cb57d54d5800b53002d4801b4f006d3b2e34d00297f5325bd3c95c00a5300693c01a4b00691c01a430168fed723d0328ef4e2390328df4d2350168cf0323100257c0c95b01655c0095300652c0194a0065240194700651801943cb8504019370064d8019350164bf0212e0324ac0592703248ec312200217c0285b83415c0085300613c0184b00611c018430160fc5303d00a0ec028390260df4c03500a0cc028314840bc0282b39c09c0282302607c0281b01605c028130124f00494c02e5100e93c01a4e00793401a4c00281801e05001d6900358400c6e0031b40ac6500318800b6602ad9401b5e006d6801b56006d4800b4e002d340da5d00696801a5600695404a4e01290805a3d01a8e405a3501a8c40096e0025a8009660025880195e0365740494e02a5340494c00e52803946c6c5140b9440125080493e02a4f40493c02a4e80693901a4e00a936d284d40b9340124c8069310124c00192e0064b40a83d00a0e74903500a0c40f81d00a0640f81500a0440ad6c0071b34326ccfc9800396800e5900895400e510039340069000ab59002d4405a4dd1892b452460169140aa3e02a8c80095d00256800956ccc5540594d00e5280394601651403944cb44f40393a00e4db1a13500e4d00192e0064b40085d8141540281900a0440393400e49006d6c006db34336000e5a00396402251003924006d7801b5d006d5405b5201296400a5101655b41155002528009460064f80593d00e4a8039260021340984500a0640281100e51001924 18 262143 7 127 11 2047 22 4194303
def cc_19_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb38698b66f536e816d034f3c4a894a804a013c1c3b02378737802e922d822988270524851996198016071600128712800e880e010d0209870980019001010002 0x1c6cdfd18001b6c006da001b6400ed8005d6e0035b401c6d0171a401c65e011840bb6d016da804b69012da005b66016d9405b64002d6800b56de8d3b6f3420169b80ba6d00e9b000a5e00296800a5600294b7e24e00692801a46da090805a3e0168f40096e0025b40095e016564009520025440593d0164d40092d0164a4009250024840986d00a1a40586500a1840085d0221540283900a0c40982d00a0a40982500a08400c5f00316c00c5700314c00b5f002d6c00b5a002d5c00b56002d4c04b4f02ad3801b4b006d1c04b43012d0800a5f00297800a5b00296800a5700295800a5300294804a4f02a93801a4b00692801a4700691804a4301290804a3f0128f804a3d00257c0095b00255c0095301653c0194b00651c0a9430124fc0493d0124ec049370164d4009330024bc0092d0124ac0392900249c0092500248c0092100217c0085b00215c0085302a13c0184b00611c028430120fc0283b00a0e40483700a0cc028310120bc0482d00a0ac0282901209c0782500a08c0282102607c0281b01605c0281300f1b005b68016d9003a6c0335b800d6d0071b401c6900719401c61decdb80ab6d02adb005b6a00eda403b68016d980ab65016d900bb6200ed8403b60002d7800b5a002d5800b52006d380bb4d02e9b803a6d00e9b004a6900e9977a2620129840aa6000692801a490069180ba410068d801a350025b80096d0025780c959002548009510164f4069390164d40693102e4a40c921d6c1b40286916c194028610021761d05502e0f40283903e0d4028310335b001c6cdd0db3703600169a005a6402295005a440164900194000ed377734add8d1803b4500297400a5a00295b6725500e93405a4a01691803a4500e91001a3e0068f40c9590025440c9390324c40592dd944ab60126016494059240021761c05500a0a40282100e8d0059240131b001b6cdd0d8005a6801699008a5401649001b4e006d3401b4500ed0800a5a00295803a46dc891401a3e00e8f4049490025040592d0164940085d0421540282900a08405a440068d001c6cdc118003b6c0129a005a6402295001a3401649004c6c01b16000c500025300094000717003c50006d7001b5001695000c5e00316800c5600314801b4d006d2401b45006d0401a4d00692403a450069040094d012524009450025040085d86c1540784d00a1240784500a10401c6c00f18003b6c006d836926cdac1b002860da49b000a5c01a950069280024900282803e09004d60d9d14004b500029b004a5801294364128d7c4900592401314004a40d9518004b600129a004a600029736425401649006c5e00317401b59006d4404a590129476215e01a5740094e01a524009420025075a05d1581540084d8601140095c01314000940 16 65535 7 127 11 2047 22 4194303
def cc_19_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9a7d2b467d31174f8a8244421cfa6c24b5f8328edd4308a1014f0327801301898004b8125c012c04910a4742a2e18c0ae60002dc496a08ab143ab617cb0155401120001 0xc5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3806b4d00297c00a5b00295c00a5300693c01a4b00691c01a430328fc03a3d0328ec04a390328dc03a350328cc04a3100257c0095b00255c0095300253c0194b0065240194700650c069410024fc0093d0024ec009390064dc019350024cc009310324bc0692b03249c0692300217c0085b00215c0085300613c0184b00611c018430320fc0783d00a0ec028390320dc0783500a0cc028314a00bc0282b3d809c0282301a07c0281b03205c0281300317c00c5b02b16400c5700314c00c51002d7c00b5b002d6800b57002d5800b53012d3c01b4b006d1c04b4300297c00a5e00296c00a5a00295c00a5600294c00a5201293c0aa4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0a94f00652c0194701a50c0093f0124ec069390124dc049330124c40092f0024b40092b0024a40492700e494009230024840085f00216c0085700214c0a84f00612c0184700a10c0483f00a0ec0483700a0cc0482f0120b40282b00a0a40482701e0940282300a0840681f00a06c0d81700a04c00c5e00314803b4d006d1400a5e00296800a5600294801a4e00e93401a3e00e8e801a360068c80393901a4c40492d01a4a40492501a4840782d00a0a40782500a08400c5f00316c00c5700314c00b5f002d7800b5b002d6800b57002d5800b53002d4803b4f00ed3801b4b006d2801b47006d1803b43e70d0800a5f00296c00a5a00295c00a5600294c03a4f00692c01a4700e90c03a3f00e8f803a3d00257c0095b00255c0095303253c0194b00651c0694300e4fc0493d0024ec009390024dc009350024cc0093100e4bc0392b00e4a40092700e48c0692100217c0085b00215c0085304213c0184b00611c0284300e0fc0783d00a0ec0283900e0dc0383500a0cc0283100e0bc0282b00e09c0282301a07c0281b03605c0281300e5300a94801e5100394001a8e009a340124f00e93801e4d00493000a0e00783400317c00c5b03b16400c5700314c00c51002d7c00b5b002d5c00b53e68d3c01b4b006d1f9934300297c00a5d00296c00a5702695400a5302693c01a4b00691c06a430268fc06a3b0268dc06a3300257c0095e00256c0095a00255c0095600254c0095201e53c0794e00652c0194a00651c0194601e50c0e94201e4fc0493e01e4ec0393a01e4dc0393601e4cc049320024bc0092e00a4ac0292a00249c0092600248c0092200217c0085b002168008570021580085300a13c0184b00611c0284300a0fc0283b00a0dc0283300a0bc0682e00a0ac0082700a08c0282200a07c0681e00a07400c5f00316fa345900315c00c5300314400b5f002d6c00b57002d4fa234f006d2c01b47e7cd0c00a5f00297800a5d00295f5c25500294c00a5203293c01a4b00691c06a430368fc06a3b0368dc06a3300255c00956d705540c94fe785380194b0065280194700651806943cd45080d93fe744f80693bb9c4e80d937e6c4d806933a9c4c80092f0024b80092d00217c0085b00215c0085357413c0184b00611c0284349c0fc0283b3d40dc0283301a0bc0282b03609c0282301a07c9101d00a06c0281903605f9801500a04c02811e1cdb004b600069b001a6800e99001a600175b800d6d0335b001c6d0171a801c690171a001c6600719401c6400316800c56006db801b6d006db000b5e002d6800b56002d4801b4e016d378626d0169a405a65e0098401a49de09040ba3de588e40ba35da08c40096e0025b40095e016564009520025440594d0065140093d0064e4009350024c40986d00a1a40586500a1840085d0221540184900a1040983d00a0e40983500a0c78535c012d339324800e9138f234ddcd439334c012d0001a5801694003a440231a000c6000716005c50012d337625000e8f38e23001653001940e4413002840e3c8f38d0240128e38d234012d238e3440029b008a64dfc97003a4c0324a00092400a0a38c024026d7002b4c87c1900284801e11001c5800b14002b4c00a1400783c00a0c000c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3805b4d00297c00a5b00295c00a5300693c01a4b00692401a4700690f75241e508fc03a3de488ec04a39e408dc03a35e2c8cc04a3100257c0095b0325640095700254c0095100653c0594d00652c01947006514009430024fc0093d0064ec019390024dc009350024cc009310164bc0c92b01649c0c92300217c0085d00216c008578781540085300613c0184b0061240184700610c02841e280fc0783d00a0ec02839e240dc0783500a0cc028314980bc0282b3cc09c0282302607c0281b01605c02813e1516001c54006d7004b58006d5001b50dd09038723800e8d000b4401651001c6ce1518001b6c006da001b64012d8000b5c022d50069380164d005d6e0035b405c6e02f1b404c6c00317800c5a00315800c52006db405b69006d9786361006d3784349006d140bb410169a805a690169a005a6600e99403a6402e98400a5a00295805a460169140ba3edcc8c80096e0025b40095e016564009520025440094d016524009450025040592d0164940986d00a1a40586500a1840085d0221540984d00a1240984500a1040282900a08400b5e002d6800b56002d4801b4e00ed3403a4d00691403a3d0068e401a350068c40593d0124e4059350124c40085d0421540783d00a0e40783500a0c400c5f00317800c5b00316800c5700315800c5300314800b5f002d6c00b57002d4c01b4f006d3403b4be08d2401b47006d1403b4300ed0400a5f00296c00a5a00295c00a5600294c03a4700e91803a4500e8fc03a3e0068ec01a3700e8cf7123200257c0095b00255c0095300253c0094d00e52c0494900251c0094500250c009410164fc0193b0064df3713300e4bc0592d0024ac0392700e4940392300217c0085d00216c008570421540085300e13c0384d00a12c0284900e11c0784500a10c028410420fc0183b0060dc0283300e0bc0282b00a0a40382700a08c0282102607c0281b01605c02813dc0d4004b4802ed137f25c00695003a4c00692001a4400690000b44 17 131071 7 127 11 2047 22 4194303
def cc_19_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa447c61bad6dad53c79e63c031513858ac04558ceec60160069b69cce1a5c172b0686ddb8565bc0cd9896ac435601a212cb8b585b21d4cc3963c4b101c07a0c3c02003c 0x4b68002d9000a6c0129a000a64002983b912801649000a6c00a9a000a640029800282801e09004d6e0035b400c6d0071a400c6500318401c5900314400b6d006da400b65002d8404b59002d4404b4d006d2801b46006d1400a6e0029b400a6c00297800a5a01296404a5800294800a5100294001a4e01293401a3e0068f7be16d0325a76a1650325840095dd98556f21390124c40492dee04a7b0125012487bd06d00a1a64806500a1840085d90c1540482d00a0a7ab02500a08400c5f01317800c5d002d7c00b5d006d6c01b59002d5c00b55002d4c00b51002d3c00b4b006d2400b47002d0c00b4100297c00a5d00696c01a5900295c00a5500294c00a5100293c00a4b01292400a4700290c00a410068fc01a3b0068dc00a3302257c0595d02256c0695902255c0595502254c0695100253c0094d00252c00947022514009430064fc0193b0064dc019330124bc0b92b02e49c0492302217c0785d00a16c0285902215c0785500a14c0285100213c0084d00212c00847022114008430060fc0183b0060dc018330120bc0282b02e09c0282303a07c0281b03a05c0281300317c03c5b00f15c00c53002d7c03b5b00ed5c00b53006d1c01b46006d1400a5f01296c04a5700294c01a4700691800a4500291001a3f0068f801a3d00257c0b95b02e55c0095300e53c0394b00e51c0394300e4fc0393b00e4e40393700e4cc049310124bc0492b01249c0492300217c0285b02e15c0085300e13c0284b00e11c0284300e0fc0283b00e0dc028330120bc0282b01209c0282304207c0281b04205c02813ee49b006a60d909500096c0025a0059640025800095c02255001c6c02f18003b6c012d8000a6c0029a005a6400298000a5c02295001958042540039480125000293c00a4e00593400a4c00283801e0d004c5d00716801c5600715400b6e012dabb8366002d8801b5e012d7401b4e006d340ca6ad8c99801a5e00694804a4e00692404a4201290404a400128f804a3d0128f00ca350128c804a310128c00096e0325abb71660025880195e006568019560065480194e006528019490065200394600650801941006500049360324d4059340124b80492d0120f402839ea00d4028310320b47002503207402819ed805402811ed09b006a600465b00396800e5900696000317c01c5b00715c00c53002d7c04b5beccd5c00b53006d3c01b4b006d1c01b4300297c06a5b01a96806a57d8495800a5300693c01a4e00692c01a4700690c01a420128fc04a3e0068ec06a370128cc04a3200257c0095e01a56c0695a01a55c0895600254c0095200653c0194e00652c0194a00651c0194600650c019420064fc0193e0064ec0193a01a4dc039360064cc019320124bc0492e0124b40085f00a16e3f05700214c0184f00612c0184700610c0483f00a0ecfa03700a0cc0682f01a0b40282b01a09c6e02500a08c0681f01a0740281b00a0640681701e0540281300a04400b6c022d9000a3c01a8e000a340028c000a6c01a9a000a6400298008a5800294001a300165b00c960d7c5500493001a8f002a3800a8d002a3000a0a00782401317401c5a00715801c55002dbbb136ada8d9800b62006d7801b5a006d5801b52006d3803b4a032d240cb48006d1801b42006d0401b400029b804a6aec099800a6200697804a5d00693801a4d0328f804a3d01a8f3a116ad785980195e0065480494e03252404942012504049400124f80493d0124b80492d0124b00c92901248804921012483af03d00a0e47103500a0c40482d00a0a7a702500a0849401d1b405400c5f00716c01c5700314c00b5f012d6c0db57002d4c01b4f006d2c01b47006d0c00a5f00297805a5b02296805a5701695800a5300294801a4f00693801a4b00692801a4700691801a4300690801a3f0068f805a3b00e8e805a390068dc01a360068cc01a320068c401a3000257c0595b036568059570165580095300653c0194e00652c0194700650c019420124fc0493e0164ec059390064dc049330124c805931b184c00492f0124b80492d00217c0285b02615c0085300613c0184b00611c018430120fc0283b0260dc028330160bc0782d00a0ac0282901609c0582500a08c0282101607c0981d00a06c0581701605402813002db008b640028f002a380028d000a300029b002a6800299000a6002296000a5001e1b0028608f015004a4c00a91004a3c00a8e002a3400a8c3a91380164d3a923c01a8c00293c00a4e00593400a4c06c02400a06007814006d0006a3c00a8e002a3400a8c0049400164b00c92001e0f0028301ac05004c5d00716801c5600715400b6eeb0daa48366002d8801b5e006d6801b56006d4801b4e00ad2801b46006d0800a6e0129abab26600298801a5e01297401a4e00693402a3e00a8f402a3cbb852404941ea84f40c9391c44d40c9310124b7a8129e9c4940492100a1aa3b06600617801852012138028420120f80283d0120b80282d0120b00282900a0880282100a0800281a1a805800c5f00716c01c5700314c00b5f012d6c0fb57002d4c01b4f006d2c01b47006d0c00a5f00297807a5b02296807a5701e95800a5300294801a4f00693801a4b00692801a4700691801a4300690801a3f0068f802a3b00a8e801a370068d801a330068c80095f03e56c0f95700254c0194f00652c0194700650c0493f0424ec109370124cc0792f0164b40792b01a4a4079270164940792301a4840085f00a16c0285a00a15c0785600214c0184f0061380184b00611c018430061080283f0120f80283b0060dc0283300a0c80282f0120b80282d00a07c0281b00a0680281701e0580281300317c01c5b00715c00c53002d7c04b5bf00d5c00b53006d3fba34d006d2c01b4a006d1c01b46006d1400a5f00297804a5befc96bbc257eec95800a5300294801a4f00693bba24d0068fc01a3e0068f40095fe7c56f5d15700254c0194f00652c0194700650c0493fbcc4eeed139b404dc04933b144c40492fc0c4b7b512bec84a7ae127eb449404923a6c4840085f00a16e3a05700214c0184f00612c0184700610c0483f00a0ecf903700a0cc0482f4a80b40282b00a0a7a6027e940940282300a0849201f00a06c6901700a04c00c5f00317800c5d006d7c01b5b006d5c01b53022d3c08b4b022d1c08b4300697c01a5b00695c01a5302293c05a4d01a92c08a4a02291c08a4601691401a430328fc06a3b0328dc06a3300657c0895d00656c0195a00655c019560065540195302253c0594d00652c0194a00651c019460065140194400650c0893f02a4f80693b0224dc069330224c80092f0024b80092d00617c0185b00615c0185302213c0284b02211c0284303a0fc0283b03a0dc0283301a0bc0282b03209c0282301a07c0881d00a06c0881703a054028130075a400d610031b800c6a00319800c620071780bc5d006d6801b59006d580bb51006d1801b450029b800a6d03299400a6201693406a4901691406a4101a8e406a310025980c9650065780195a0065580195200e5380b94d00e5300a94a01a5240694802a5180c94502a5100394201a504039400124f80393a00e4d8049320024b80092d02e1340284903e1140284103207402819e680540281101a8f00492c01248006a3c0075a400d6102f17401c5a00715801c55002db800b6a002d9800b62006d780bb5d006d3801b4d0029b800a6d03299400a6201a92406a410168f40ca3a01a8e406a38e848d805a350368d006a310025980c9650065780195a006558019520125380394a00e518049420124f80c93d0124f00c93a01a4e406938e804d80c9350364d00493201a4c4049300024b80092d03e0f40283903e0d40283103207402819e6405402811 17 131071 7 127 11 2047 22 4194303
def cc_19_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c80271029c40270029ac2a68859961a3a5786cfa1b0085a26158284229f5b67aa59c0556ee25bb016e0199d365cf4d4a534932d024536b3cb34f2255061cf0f12c3808082bc0041 0xf784f3dc01401a4e3dc13401a923dd2440025b008964f345700594c02a4f00093400a063db01403ad7002b4c9801900284801e11001c5800b14002b4c00a1400783c00a0c000c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3803b4d00297c00a5b02a96400a5700294c00a5100693c03a4d00692c01a4700691400a430028fc00a3d0068ec01a390028dc00a350028cc00a3100257c0095b00255c0095300653c0194b0065240194700650f44141f8c4fc0593df844ec06939f7c4dc05935f684cc0693102a4bc0392b00e49c0a92300217c0085d00216c0085797c1540085300613c0184b0061240184700610c02841f640fc0783d00a0ec02839f600dc0783500a0cc0283102a0bc0282b00e09c0282325c07c0281b1ec05c0281300717c03c5b00f16401c5700f14c0ac51002d7c00b5e002d7403b4f006d2c01b4700ed0c00a5f00297800a5d00297004a4f00692c01a4701290c00a3f0028f800a3d00e57c0395b00e55c0395302a53c0194b00651c0a94300e4fc0393b00e4dc039330124bc0492b01249c0492300e17c0285b00e15c0285302a13c0184b00611c0284300e0fc0283b00e0dc028330120bc0482d00a0ac0482702e0940282303a07c0281b03a05c02813f4d1a001c64006db006b68006d9001b60d0c503d51380164d000b4400e91001c6cf4d18001b6c006da001b6401ad8000b5c022d5004a3800e8d003d6e0375b406d6c00f1b800c6d00317400c5900315400c51006db403b69006d97d4361006d77d2359006d540db510029b800a6d00297403a5900295400a5100293803a4900290800a4100e5a80396900e5a00396600e594039640365840395600e5540094a0025180d93ed084c80392a00e4980e86d00a1a40386500a1840d85d00a1640e85500a1440084d0221140281900a04400b5e002d6800b56002d4801b4e016d3403a3d0128e403a350128c40594d0065140393d0064e4019350064c40085d0261540783d00a0e40783500a0c400c5f00317400c5b00316400c5700315400c5300314401b5f006d7405b5bf40d6401b57006d5405b53016d4400b4f002d2c00b47002d0c00a5f00297405a5b01296400a5700295400a5300294400a4f00292c00a4700290c03a3f0068ec01a37f048cc0395700e5580395500253c0094b00252800947002518009430164fc0593e0064ec019370164cf401320024bc0392b00e4a80392700e4980592301617c0585d00a16c0285901615c0785500a14c0285100213c0084d00212c00847026114008430260fc0183b0060dc028330260bc0282b00e09c0282301607c0281b00a0640581700a04c02811cfc94006a48036913cd15c0065500594c0065200194400650000b440071b3cd460006db001b68006d9005b6000f5b800d6d0071b403c69007197ce461002db800b6d002d7803b59002d4800b510369b403a6a00e9a403a6800e99803a6500e99000a5a00295b5124ecf890803a3a00e8d80396e0365b40596c0025780095a00255800952f305380194a00651b3a14200e4f80093a0024d80093200e4b80392d03a1b40286900e194028610021740885500a0a40282103a0740281903a0540281100317c00c5b00315c00c53002d7c00b5b002d5c00b5300ed3c01b4b006d1c0cb4300297c00a5b00296800a5700295800a5301a93c0ca4e00692c01a4701a90c06a4201a8fc03a3b00e8e803a3700e8d800a3300257c0095e00256c0095a00255c0095600254c0095201a53c0c94e00652c0194a00651c0194601a50c0694201a4fc0493e0024ec0093a0024dc009360024cc0093200e4bc0392e00e4b40085f00216c0085700214c0c84f00612c0184700a10c1083f00a0ec0383700a0cc0682f00a0ac0282901a09c0282300a0840681f01a0740281b00a0640681701e0540281300a04400c5f00317400c5b00316400c5700315400c5300314401b5f006d7407b5b03ad6401b57006d5407b5301ed4400b4f002d2c00b47002d0c00a5f00297402a5b00a96400a5700295400a5300294400a4f00292c00a4700290c03a3f0068ec01a370428cc0795f0165740795b01a564079570165540795301a5440094f00252c0094700250f5013f0064ec01937ce44cc1092f00e4ac0392704248c0285700e1580285500213c0084b002128008470021180084300a0fc0783e0060ec0183700a0cc028320020bc0282b00a0a80282700e0980282300a07c0781e00a06c0281700a04c0281200317fd645e00317401b5f006d7403b5bf1cd6401b57006d57e4353f5cd4400b4f002d2c00b47002d0c00a5f00297800a5d00293c00a4e00292fd624900290c00a4200290403a3f0068ec01a37f008cfd115ff3c5740395bb9c56403957b60557cb153f285440094f00252c0094700250f4f13f0064ec01937ce04cf0712f00e4ac03927b2048c0e85ff241740285b00a1640385742c1540285300a1440084f0021340084b00211e5d04500210d6103f0060ec0183700a0cc1082f00a0ac0382700a08c9601f00a06c7801700a04c00c5f00316c00c5700314c00b57002d5803b55006d3c01b4e00ed3400a5f00296c03a5900295c00a5300294400a4f00692c01a4700690c03a3700e8d803a3500257c0095b00255c0095300653c0194b00651c0194300e4fc0393d00e4ec0693900e4dc0593500e4cc0393100e4bc0392b00e49c0392300217c0085d00216c008570221540085300613c0184b00611c0184300e0fc0383d00a0ec0283900e0dc0783500a0cc0283100e0bc0282b00e09c0282303a07c0281b03a05c0281300317c03c5e00317400b5f002d7401b5b006d6400b57002d5400b53002d4400b4f002d2c01b49002d1c00b43002d0400a5f00297400a5b00296401a5700695400a5300294400a4f00293400a4b00291c03a4500290c00a3f0068ec01a370068cc0895f0165740895b01a564089570165540895301a5440094f00252c0094700250c0193f0064ec019370064cc0a92f00e4ac0392702a48c0885f01e1740285b00a1640885701e1540285300a1440084f00212c0084700210c0183f0060ec018370060cc0a82f00a0ac0382700a08c0e81f00a06c0e81700a04c00c5f00716c01c5700314c00b5f02ad6c03b57002d4c01b4f006d2c01b47006d0c00a5f01a96c06a5700294c01a4f00693801a4b00691c01a4300690806a3f00e8ec03a3a00e8dc03a360068cc0095f0025780695b01a56806957022558009530025480194f0065380194b00652801947006518019430065080693f0124f80193b0064e8019370064d8019330064c80392f00e4b80392d00217c0285b96415c0085300613c0184b00611c0184302a0fc0283b00e0dc0283301a0bc0282b01a09c0282301a07c0681d00a06c0281901a05c0781500a04c0281100317c01c5b00715c00c53002d7c00b5e016d6c08b5a016d5c05b56002d4c00b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b4200297c0aa5b00e95c00a5300693c01a4b00691c01a430068fc01a3e0068f401a3c0068ec01a390068dc01a350168cc05a320128c40095f01656c0595700254c0194f0065380194b00651c019430065080393f00e4f80393d0064bc0392b00e4a80592900e49c0392601648c0592100217c0285b02615c0085300613c0184b00611c018430160fc0783d00a0ec028390160dc0583500a0cc028310260bc0282b00e09c0282301607c0281b01605c0281300317c01c5b00715c00c53002d7c00b5e01ed6c08b5a01ed5c07b56002d4c00b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b4200297c0aa5b00e95c00a5300693c01a4b00691c01a430068fc01a3d0068ec01a390068dc01a3500a8cc02a3100257c0f95b03e55c0095300653c0194b00651c0194301e4fc0593d01e4ec0693901e4dc0593501e4cc0693102a4bc0392b00e49c0a92300217c0285b00a15c0085300613c0184e00612c0184700610c0184200a0fc0383e00a0f40182f00a0ac0282a00a09c0382600a08c0281f00a06c0281700a04c00c5f00716c01c5700314c00b5f002d7803b5bf1cd680ab57f18d5800b53002d4801b4f006d3bba34d00297c0aa5b00e95c00a5300692c01a4a00692401a4700691801a43ee890401a370068d801a3500257fa215bde455c0095300653c0194b00651c0194300e4fed713d02a4efc513902a4dfc413500e4cee413102a4bc0392bbd44a40392702a48ec712100217c0285b96015c0085300613c0184b00611c0184300e0fd0a03d00a0ec0283902a0dfc303500a0cc0283102a0bc0282b00e09c0282325407c0281b1d805c02813012da000b640169b004a6804699004a60ed04a00592400f5b800d6d0071b401c6900719400c61002db800b6d002d7803b59002d4800b5100ed3401b4a006d1801b4500e9b804a6d0469b000a5e00296800a5600294801a4e00e93401a3e0068f7c116d00e5a403965032584039390124c40492decc4a40d9250124841086d00a1a40386500a1840085d0421540482d00a0a40f82500a08400c5f00316c00c5700314c00b5f002d6c00b57002d4c01b4f006d2c01b47002d0c00a5700295804a5500693c01a4e01293404a3f0128f804a3d00257c0095b00255c0095300653c0194b00651c019430124fc0493b0124dc049330124bc0492d0124ac0692901249c0592501248c0492100217c0085b00215c0085300613c0184b00611c018430120fc0283b0120dc028330120bc0482d00a0ac0282901209c0782500a08c0282103a07c0281b03a05c02813 18 262143 7 127 11 2047 22 4194303
def cc_19_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xf767f0f5b389f7156a4e7c893df996d54f5668a8260f29e4fd3152589c18176e09840480818180c00000c 0x317c00c5b00315c00c53002d7c00b5b002d6800b57002d5800b53006d3c01b4e002d2c01b47006d0c01b4200297c00a5e00296c00a5a00295c00a5600294c00a5200293c00a4e00292c00a4a00691c01a4600290c00a420128fc04a3e0128f40095f00256c0095700254c0194f00652c0194700650c0493f0124ec049370124cc0492f0124b40492b01a4a404927016494049230124840085f00216c0085700214c0184f00612c0184700610c0483f00a0ec0483700a0cc0482f0120b40282b00a0a40482701e0940282300a0849b01f00a06c8001700a04c00c5f00316c00c5700314c00b5f002d7800b5b002d6801b59006d6000b57002d5800b53002d4800b51002d3c00b4e006d2c01b4a002d1c00b46002d0c00b4200297c00a5b00296803a5900295c00a5600294c00a5100693c01a4e00692c00a4700690c01a4200e8fc03a3e00e8f40095f00256c0095700254c0194f00652c0194700650c0393f0164f40393b00e4e40393700e4d40393301a4c40392f00e4ac0392700e48c0085f0021740085b00215c1085500214c0184f00612c0184700610c0383f01e0f40283b00a0e40383700e0d40283300a0c40382f00a0ac0382700a08c1081f00a06c1081700a04c00c5f00316c00c5700314c00b5f002d6c00b57002d4c01b4f006d2c01b47006d0c00a5f00296c00a5a00295c00a5600294c01a4f00693800a4b00691c01a4300690806a3f01a8ec06a3701a8cc0095f0025780095b00256800957002558009530025480094f0025380094b00252801947006518009430025080693f0124f80693b00e4e80693700e4d8069330124c80692f01a4b80692d00217c0085b00215c0085300613c0184b00611c018434bc0fc0283b4580dc0283301a0bc0282b01a09c0282301a07c0681d00a06c0281901a05c0781500a04c0281100317c00c5b00315c00c53002d7c00b5e002d6c00b5a006d6401b58002d5c00b56002d4c00b52002d4400b4f002d3801b4b006d2800b47002d1800b43002d0800a5f00296c00a5700294c01a4f00692c01a4700690c05a3f00e8f405a3b0128e405a3700e8d405a330128c40095f00256c0095a01656400957002558009530025440194f0065380194b00251c019430065080593f0164f80593d0164bc0592b01649c0592300217c0085d00216c008570261540085300613c0184b00611c018430160fc0783d00a0ec028390160dc0583500a0cc028310260bc0282b02609c0282301607c0281b01605c0281300317c00c5b00315c00c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52002d3c00b4e006d2c01b4a002d1c00b46002d0c00b4200297c00a5b00295c00a5300693c01a4b00691c01a4301e8fc03a3d01e8ec04a3901e8dc03a3501e8cc04a3100257c0095b00255c0095300653c0194b00651c0194301e4fc0593d01e4ec0693901e4dc0593501e4cc06931c284bef712bb7849eca12300217c0085b002168008570021580085300613c0184e00612c0084700610c0184200a0fc0783e00a0f40282f00a0ac0282700a08c0281f00a06c0281700a04c00c5f00317800c5d00315c01c5500314c00c52002d5c00b56006d5400b4f002d3800b4d00297c00a5bfb096400a5700294c00a5100693c01a4b00691c01a430228ffc723d0468eff22390468dff12350228cfbf23100257c0095be8c5640095700254c0095100653c0194b00651c019430224ff5613d0464eff01390464dfef1350224cf35131c244bef612bb7449ec912300217c0085d00216c008579bc1540085300613c0184b00611c018430220fd6403d00a0ec0283903a0dfee03500a0cc028314b80bc0282b45409c0282326807c0281b1fc05c0281300317c00c5e00317401b5f006d6c01b57006d4c08b4f00ed3404b4b022d2808b47022d1803b45006d0c01a5f02297401a5b00696801a5700695801a5500694c08a4f00e93401a4b00692801a4700691801a4500691001a430028fc00a3e0028f40195f00656c0195700654c0894f02252c0894702250c0493f02a4ec0a9370124cc0492f0224ac0c92902249c049230224840185f00616c0185700614c0884f00a12c0884700a10c0483f00a0ec0a83700a0cc0482f0220b40282b02209c0e82500a08c0e81f00a06c0e81700a04c00c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3804b4d00297c00a5b00295c00a5300293c01a4b00692401a4700690c04a410028fc00a3d0028ec00a390068dc01a350028cc00a3100257c0095b00255c0095300653c0194b00651c0194302a4fc0593d02a4ec0693902a4dc0593502a4cc069310124bc0a92b02a49c0492300217c0085b00215c0085300613c0184b00611c0184302a0fc0783d00a0ec0283902a0dc0783500a0cc028310120bc0282b02a09c0282326407c0281b1f805c0281300317c00c5b03316400c5700314c00c51002d7c00b5b002d5c00b5302ad3c01b4b006d1c04b4300297c00a5b00296800a5700295800a5301a93c01a4b00691c06a430128fc04a3e0028ec06a370128cc04a3200257c0095e00256c0095a00255c0095600254c0095201a53c0c94e00652c0194a00651c0194601a50c069420024fc0093e0024ec0093a01a4dc039360024cc009320124bc0492e0124b40085f00216c0085700214c0c84f00612c0184700a10c0483f00a0ec0b83700a0cc0682f00a0ac0682700a08c0681f01a0740281b00a0640681701e0540281300a04400c5e00314800a5e00296800a5600294801a4e01693404a3e00e8e803a360128c80594d0065140493e0124c80492d0064a4019250064840782d00a0a40782500a08400c5f00316c00c5700314c00b5f002d6c00b57002d4c0ab4f006d2c01b47012d0c00a5f00297800a5b00296800a5700295800a5300294805a4f01693801a4b00692801a4700691805a43fa490800a3f0028f805a3b00e8e800a370028d800a330028c80095f00256c0095a00255c0095600254c0594f00652c0194701650c0493f0124f80593b0024dc049330124c80492f0124b80492d00217c0085b00215c0085302613c0184b00611c028430120fc0283b0260dc028330160bc0782d00a0ac0282901609c0582500a08c0282101607c0281b01605c0281300317c00c5b03b16400c5700314c00c51002d7c00b5d002d6c00b5702ed5400b5302ad3c01b4b006d1c04b4300297c00a5e00296c00a5a00295c00a5600294c00a5201e93c07a4e00692c01a4a00691c01a4601e90c0ea420028fc00a3e00a8ec02a3a0028dc00a360028cc00a3200257c0095b00255c00953d5053c0194b00651f491430124fc0b93b02e4dc0493301e4bc0592d01e4ac0692901e49c0592501e48c0692100217c0085b002168008570021580085300a13c0184b00611c0284300a0fc0483e00a0ec0083700a0cc0283200a0bc0482e00a0b40281f00a06c0281700a04c00c5f00316fec45900315c00c5300314400b5f002d7800b5d002d5fd6355002d4c00b5202ad3c01b4b006d1c04b4300295c00a56f589540aa4ffac93801a4b00692801a4700691804a43efc90800a3f0028f800a3d00257c0095b00255c00953d4c53c0194b00651f481430124fc0b93b02e4dc049330124bf0612d02e4afea12902e49fe812501248ea712100217c0085b00215c0085358813c0184b00611c028430120fc0283b02e0dc028330120bd2d02d00a0ac0282902e09fe702500a08c0282126007c0281b1f405c02813f549b006a600065b00196800e5900196000f5b800d6d02b5b001c6d00f1a801c6900f1a001c6600719401c6400316800c56006db801b6d006db000b5e002d6800b56002d4801b4e00ed3400a6e0029b400a5e00e96400a5200294403a4d00691400a3d0068e400a350028c7d416d00e5a403965f3858401949d1c5040d93df944e40d935ce84c40e86d00a1a40386500a1840085d0221540184900a1040e83d00a0e40e83500a0c7d335c01ad33e2148016513de134d18943e224c01a9000195800e540059440231a000c6000716003c5001ad3003a4c006903451500164f3dd130f8013002840 17 131071 7 127 11 2047 22 4194303
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_31 (Nat.sub p 992)) (cc_19_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_19_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_19_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_19_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_19_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_19_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_19_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_19_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_19_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_19_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_19_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_19_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_19_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_19_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_19_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_19_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_19_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_19_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_19_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_19_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_19_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_19_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_19_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_19_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_19_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x7dc8e7ee46bf7139fb89afdc0d401697f3c59f9d277ce4a7e9485f3925f9c1280292fe5273e4b53f609ffc4933d8277f004cf609bfbc4f3db489ee134f6c0a7b04cfd807fec037f25a8f92927d5271e9361f4e307a4d67c92bfe8359f24aef99187cd8c1e614ef24a9f92547c90ba00a47f0dad786d5bc3273e1935f0c1a8028ffc12dbd2b57e952d77a5b7bd0dbd2a57e952b74a937b94d9db366ed8b376c057a5257da26cecdabf4a4a7af6d5d7a66ebc1ef4a49fa524bd3b6ae9d3374e4f7a9479d3929e9c92f4a09fa504a00a33e622cf30d3fa046dd0136e61a1f3053b9827dce342e609b732d3f99687cc015004a5f2c8e7586a7c4a3fe4da67128ef91099c4a37e3d1e718d138d469c6024e2519f120ff8906fac351e1d1c708d87858c1c2349d612ff04d27584bbbf461dfe306fc93b584a7ac251de9b76f498b5847faf462dd9a56ecd1b5e8c1ba360d79b76e49175e6d9b8460d79b16bc9bb5e4dbaf26cdac366bc997694d9af262d9e286bc957648c1b2254d78956c457b5e251afc60d7caa6bc49b58467ac149d651feb44a359467ac05d004a3e98d6b4c6adaa025d312dea0dbb502c5a806dd312be988e74c46ba60350049fe924d74906b8635bce63168a92b4548d9cc60d0db06729bb412ab9ca6ccfe3067298b392dd9c96dce4b667258b390db86357cddb6e1895f0c2b598b6dcce30662d57310db86157c30ab6185372d8c193c66c9db3652db3296a993966c9c1ae184ff244bd9205dc85ab644db3212af8613ec5a3563a5b31d0d98b466c59b5635183166cd8c254c58b362c1370c26f86136c393561c92b0e2cd88148c38a761c51b0c02f8601500499e14116f98b78426cbe5abdf296af94ad7ca4ebe5215f253b012697c943becabdfc55afb24b7e134bec0bdf250af904a0092fbdc22dc116ee069d7a134b81a1ddcd5ef14ad77136bbc9a5dc0dee06857616cb812bdc08fee047d7023db80ad5c055ae029d70142b8da15c04dae025d7001500495dbc116cc8b76635ab65a8db2d42d90b966356b31a7598d0ed24b769257b4817da409ecc68566243b30a1d984bacc2536603d00493d941168f8b747b57a3da758c8d28f68547a57a3d275848d28f4856014ca3d1bd7c4f28f46d5e13ca3d1ad740d6a969754a3eaa519d6692eb348f5982facc13d528caa925f5793fabc99d524baaa49755247aa817d5409ea925b47a34a3cad5488d2a54695206da3cabd44d468f2ad50035a7e2d51e53a9c2a94e014a3ca151e4fa8f27b4792ea5d1a51e4b6926894a344a493552459a8f02f48142a3c0a80248e8c47346139599a9ce28fe8969938a3ba18a650c5027146f41a3ca0c984fed127f251402349fc924e28ce7127f3e24c9c49dcf293279481389379d9184ec4f2724893913c9cc9a4e44d271266b3351599a4cdc8e26a6c3364609a9a4cd4525664bf343495992ecc7186658c131a4e98c94acc94d664a33003e979a8cbc9016648b2cb6e965314b45b259272b323f8ee314a8d2a552812a3468ee304a4d823b6dd282458edb649d1823b6c51da6e8ed36c769b2492d91da659193648c4a23b4c5224508ed2ac81182406d92016c8ec94c791823d6811e1548ec132cc8ce39271183618de30460d26352911826d8cc94460986316d918249598afc54d262d2711523f8ad2a4548cd662bb11461889b6c44d86258c11114e88db64444f9662a6b315187c1f42cd461647f0c46086136434d42184b90c12885919c2c5016628b0736e83936c1c956106d90826c8391cc1c5896627ef4462825254149020948cf446081caa3d0db6048c10216c7a1aac04d81e84dd001457a1363fd181e84c4f416e7a0b6bf4d41f94aaf416c7ddb63d0595f42d8fa13c7a0b13e5141e82aaf6c607b5aa3da9b1ed2d8f413e7a6303d4d01e90a8f401659899bcc911d78c2ebc5975d373c2d65e1692eba6c77a303bcd81d749ceb96275cb03b1181d84d8ec16c75ca12cc4bdd5288e2c617162cb8ad89c56c0e7c6073db638ad09c52dce5359729a4b948c9c52d8e3c6071db038a539c525cb312b70da4373185b98b2dcb626fa2cb7c939b96c0dd4606e936374981b9684b31276dca22cf185678b2b3b6e6c9a4b64515676d8b3b6259da735c511ac8c0d636c59da13529b1a94c0b3a6e691a4b488f9a4464d214559d36342db1a16c0b3a6267d362ce9399d288cd460669b63349b167484cc13462da8b16d258b4a4c9b4964d1f3169418e6a0c725c63c9231c9418b464c625c62c96ace8d1672dcc424061d1a2ce5b581692c0a3e605193024f981264b396c5f2302fad417d4a0be23459cb2af25b179298b39625dd202ec8d1672aab8c585c5b02e29b1712d8b394e5b2302d8db16c4d8b616c59ca12d494168468b405459c0b2cc48c0108e98b5a4c5ab26296d314ae98a394c51aabcd25312b6ae26c56d1ca6255d576b6ac16c55daba624e53126aaa24454a352a51993125ea814453a3529d19931256a634852a352951993124ea41444fe3527f19945470a1b5a50dab27e8d1408b4a04564fcae26248d3228a990454ecb626407d390d89901b4dd3026405d352a0999244cc2626404d310ac0083f4bca4a3316d194b48ca5646527232909286bc9415e464ada49185258c09224e464aba449991929e8f366478a2a3c4d5192868c92946da12324951909c0082f45ca622c5249d8b64eb5a431a8a1e4fd0f2768793743c99a18d410c2b886150275ab13ad39092524eb433f12d9f895cfc25e8223c3f095a04da0fc24e8012c3f51a1fc490fd2c87e123275a11f44a49d4867b4523dda81ec5789d2b67a3483b6309e4938ed6c0774603b9361dc980ed6844e9573a1b51d5180e86cc74349274a79991a8e48c07216c33233199144e04747023633228198538cc29a6614c36e34198514d98a06613d34dad1aad40d54b869b5634d1f1984f0d16a0661353362819a0f0cd06866016274a19944a0c58a4643503152f18d140c52a44e93f30c9417ed0cbf49c601252fca113a4f4b68a45b25e2ee2816c948b96a05b15e2dca616c5489d2664e9312cd2613a4bc9d2464fb492bca493e8c89f2a053b512ac9f14e940a86a05415029d1913e1149f07e5034028d181401b0a00785002c27c1993a1589d05c0082726da490716c996bc41b5b25e30906d5c8369e49a3624c9b106d0c832b447a3f23d199065588b4b64646022d2b906538832844193e20c9d10cd088326c4193220c2700207c814704034900a2d8fcd78026b63e2481e6308f4538794c0013571dd24804d3c6a474352391a91c0e4da06a46c3513a1bc970d44e06a26c358281ac120d40d8026863334f19d1c0ccd0c024b42ab511811f8c08ec6046e30233155a80aa970554a02e4601551f8ad180564d82bb5015cae0ac4a05546601256009270a31445129c0124313dae070d6c4b8c02596c12cb0070d5c4747423a3611c1b070d04382b61c15710e280704fc414981c13b0fa3407cd403826e1e13c0e5220744d0392c81c133009210048f8308a419c500cca6060d48314a01815e0091d85c4d82c6841614e0091d050d6028684143400091b03f1781f8a41245007da90449401f2bc1013c07ca90048cc024640d34a06d24034538022860c13c0089d8044cc046920935104c1f0245400448a0223f0353601a4a00d05002233029a80141400648a0425c0191880c12404264020500082b0040780102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 1011 bds_19 (dagTraceF m_19 s_19 9 f_19) (cur_19 0) s_19 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_6 : treeBlockF 192 224 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_7 : treeBlockF 224 256 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_8 : treeBlockF 256 288 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_9 : treeBlockF 288 320 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_10 : treeBlockF 320 352 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_11 : treeBlockF 352 384 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_12 : treeBlockF 384 416 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_13 : treeBlockF 416 448 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_14 : treeBlockF 448 480 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_15 : treeBlockF 480 512 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_16 : treeBlockF 512 544 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_17 : treeBlockF 544 576 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_18 : treeBlockF 576 608 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_19 : treeBlockF 608 640 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_20 : treeBlockF 640 672 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_21 : treeBlockF 672 704 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_22 : treeBlockF 704 736 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_23 : treeBlockF 736 768 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_24 : treeBlockF 768 800 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_25 : treeBlockF 800 832 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_26 : treeBlockF 832 864 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_27 : treeBlockF 864 896 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_28 : treeBlockF 896 928 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_29 : treeBlockF 928 960 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_30 : treeBlockF 960 992 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nj_19_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_5 (fun _ h1 h2 => treeBlockF_at nb_19_6 h1 h2)
theorem nj_19_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_6 (fun _ h1 h2 => treeBlockF_at nb_19_7 h1 h2)
theorem nj_19_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_7 (fun _ h1 h2 => treeBlockF_at nb_19_8 h1 h2)
theorem nj_19_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_8 (fun _ h1 h2 => treeBlockF_at nb_19_9 h1 h2)
theorem nj_19_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_9 (fun _ h1 h2 => treeBlockF_at nb_19_10 h1 h2)
theorem nj_19_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_10 (fun _ h1 h2 => treeBlockF_at nb_19_11 h1 h2)
theorem nj_19_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_11 (fun _ h1 h2 => treeBlockF_at nb_19_12 h1 h2)
theorem nj_19_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_12 (fun _ h1 h2 => treeBlockF_at nb_19_13 h1 h2)
theorem nj_19_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_13 (fun _ h1 h2 => treeBlockF_at nb_19_14 h1 h2)
theorem nj_19_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_14 (fun _ h1 h2 => treeBlockF_at nb_19_15 h1 h2)
theorem nj_19_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_15 (fun _ h1 h2 => treeBlockF_at nb_19_16 h1 h2)
theorem nj_19_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_16 (fun _ h1 h2 => treeBlockF_at nb_19_17 h1 h2)
theorem nj_19_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_17 (fun _ h1 h2 => treeBlockF_at nb_19_18 h1 h2)
theorem nj_19_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_18 (fun _ h1 h2 => treeBlockF_at nb_19_19 h1 h2)
theorem nj_19_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_19 (fun _ h1 h2 => treeBlockF_at nb_19_20 h1 h2)
theorem nj_19_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_20 (fun _ h1 h2 => treeBlockF_at nb_19_21 h1 h2)
theorem nj_19_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_21 (fun _ h1 h2 => treeBlockF_at nb_19_22 h1 h2)
theorem nj_19_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_22 (fun _ h1 h2 => treeBlockF_at nb_19_23 h1 h2)
theorem nj_19_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_23 (fun _ h1 h2 => treeBlockF_at nb_19_24 h1 h2)
theorem nj_19_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_24 (fun _ h1 h2 => treeBlockF_at nb_19_25 h1 h2)
theorem nj_19_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_25 (fun _ h1 h2 => treeBlockF_at nb_19_26 h1 h2)
theorem nj_19_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_26 (fun _ h1 h2 => treeBlockF_at nb_19_27 h1 h2)
theorem nj_19_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_27 (fun _ h1 h2 => treeBlockF_at nb_19_28 h1 h2)
theorem nj_19_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_28 (fun _ h1 h2 => treeBlockF_at nb_19_29 h1 h2)
theorem nj_19_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_29 (fun _ h1 h2 => treeBlockF_at nb_19_30 h1 h2)
theorem nj_19_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_30 (fun _ h1 h2 => treeBlockF_at nb_19_31 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := nj_19_31
theorem lb_19 : LowerBin m_19 s_19 g_19 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def g_20 : Nat := 0x1115155f153f3fff
def ep_20 : Nat := 0x42a2aa00000044a00002ac00004004a002a00c00004040a040c0c0011101000103030001115155015000000
theorem epk_20 : ep_20 = edgePack fullMask g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 10, g_19)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_20 : ∀ b ∈ bds_20, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 fullMask g_20 ep_20 0 bds_20 (dagTraceF fullMask rootStock 10 f_20) (cur_20 0) rootStock 10 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_20 ep_20 bds_20 0 (dagTraceF fullMask rootStock 10 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin fullMask rootStock g_20 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def wg : List Gate := [⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [12, 1]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008372896 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008372896 * 2 ^ 32 + 3938500608)) (12 - 1) := by
  rw [show canon fullMask (4008372896 * 2 ^ 32 + 3938500608) = g_20 by decide]
  exact lb_20

end PEqualNP.Outside.L_meta_82369

theorem PEqualNP.Outside.L_meta_82369 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372896 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372896 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_82369.table2_from_lowerBin (4008372896 * 2 ^ 32 + 3938500608) 12 PEqualNP.Outside.L_meta_82369.root_lb PEqualNP.Outside.L_meta_82369.wg 17 rfl PEqualNP.Outside.L_meta_82369.wfits PEqualNP.Outside.L_meta_82369.weval
