import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123286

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

def m_0 : Nat := 0xaaaa0000aaaa
def s_0 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_0 : Nat := 0x2a000002aa
def ep_0 : Nat := 0x28000000000000000000000002a000000a8000000080000020000000020000002000000000000000000
theorem epk_0 : ep_0 = edgePack 0xaaaa0000aaaa g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cc_0_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704a2941282314418810861042084108210420748e81d03a0740c901c001 0xf238751a360f1a068b8305ca22a9314488904c44221c080e26852482520108e07460284c1022060f02069ea3fe91df28df7467b13fd49de04deb267512fa495c849df246e03f641db00dd6066982f40159e09cd046601f2c0d8c05c1026000f 11 2047 5 31 10 1023 17 131071
def cc_0_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a2a0a092898881808080808080646060606044404040404040242020202004 0x3f071f034f014760938461c344d1266690320998840bc9e5c4d2d0316014a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_0_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_0 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_0_2 (Nat.sub p 64)) (cc_0_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_0_0 p) (Nat.blt p 32)
def f_0 : Nat → Nat × Nat := unpackForestF 0xf838f834063fec28ec24063b0637e3440633053f053bc64cc640c44cc4400537b13cb134b018b0140533052f052b97489740943c94300527814c814480188014052376387634043f683c6834043b04375d440433524c5244042f444c4444042b042739340423041f041b1e481e401e381e300417084c0844083c08340413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 64 bds_0 (dagTraceF m_0 s_0 5 f_0) (cur_0 0) s_0 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0_0 : treeBlockF 0 32 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 64 (dagTraceF m_0 s_0 5 f_0) cur_0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0_1 : treeBlockF 32 64 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 64 (dagTraceF m_0 s_0 5 f_0) cur_0) = true := by decide +kernel
theorem nj_0_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 64 (dagTraceF m_0 s_0 5 f_0) cur_0) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_0_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_0_1 h1 h2)
theorem nc_0 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 64 (dagTraceF m_0 s_0 5 f_0) cur_0) i = true := nj_0_1
theorem lb_0 : LowerBin m_0 s_0 g_0 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0xff000000ff00
def s_1 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_1 : Nat := 0x150000005700
def ep_1 : Nat := 0x420000000000000000000000000000000000000004000000020000001000000002000000150000005400
theorem epk_1 : ep_1 = edgePack 0xff000000ff00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1] at hb
def cc_1_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_1_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_1_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_1 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_1_2 (Nat.sub p 64)) (cc_1_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_1_0 p) (Nat.blt p 32)
def f_1 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 64 bds_1 (dagTraceF m_1 s_1 5 f_1) (cur_1 0) s_1 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1_0 : treeBlockF 0 32 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 64 (dagTraceF m_1 s_1 5 f_1) cur_1) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1_1 : treeBlockF 32 64 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 64 (dagTraceF m_1 s_1 5 f_1) cur_1) = true := by decide +kernel
theorem nj_1_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 64 (dagTraceF m_1 s_1 5 f_1) cur_1) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1_1 h1 h2)
theorem nc_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 64 (dagTraceF m_1 s_1 5 f_1) cur_1) i = true := nj_1_1
theorem lb_1 : LowerBin m_1 s_1 g_1 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xaaaaaaaaaaaaaaaa
def s_2 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_2 : Nat := 0xa002a020a02aa
def ep_2 : Nat := 0x200028000000020000000a0000a002a000800a8000a0008020a020000000020020002000000000000000000
theorem epk_2 : ep_2 = edgePack 0xaaaaaaaaaaaaaaaa g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 6, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 6 f_2) (cur_2 0) s_2 6 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 6 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xff00ff00ff00ff00
def s_3 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_3 : Nat := 0x1100150013005700
def ep_3 : Nat := 0x200420000000400000044000000000000000000000004000200020011001000130002001100150010005400
theorem epk_3 : ep_3 = edgePack 0xff00ff00ff00ff00 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 6, g_1)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_3 : ∀ b ∈ bds_3, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 6 f_3) (cur_3 0) s_3 6 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 6 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xffff0000ffff
def s_4 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_4 : Nat := 0x153f000057ff
def ep_4 : Nat := 0x42c000000000000000000000002a000000a80000040c0000020000001030000002000000150000005400
theorem epk_4 : ep_4 = edgePack 0xffff0000ffff g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 6, g_0)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_4 : ∀ b ∈ bds_4, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 6 f_4) (cur_4 0) s_4 6 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 6 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xffffffff
def s_5 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_5 : Nat := 0x131f57ff
def ep_5 : Nat := 0x44e000000000000c00a800000000020e020000000000131002000000000010105400
theorem epk_5 : ep_5 = edgePack 0xffffffff g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cc_5_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40dc2dc0dc0d42d40d40d40cc2cc0cc0c42c40c40bc2bc0bc0bc0bc0bc0bc0bc0bc0bc0bc0a46068001 0x784e0e89a1b03c3406861160ba281425c264a84413080220e13c1a2601c170302a0504c080880c0f0101a6434fc669788d1ed9a1d824faa4974891e8921d023f9e477388de3919c414f82296f851de8a1ba13f6e276d04dd9899b212f62256c049d4891a804f4e0969811cf8219c03f32076580dca8199202f1e0563009c58118a01f120362005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_5_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9290909082808072707062606060606060606060603630303030303030303006 0x80171f850780e1d83472571c1546c931aa405e57171545a53161445606150144a1312044460f11034420b10024 8 255 3 7 10 1023 18 262143
def cc_5_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b08680807270706260605250505050505050505050262020121010020000 0xc28e30234be4e2f134ba0e2e034b4522c944ae0a2b024a8d729b509a9726254964a25124920a240248c9222a44865321144 8 255 3 7 10 1023 18 262143
def cc_5_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_5 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_5_3 (Nat.sub p 96)) (cc_5_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_5_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_5_0 p) (Nat.blt p 32)
def f_5 : Nat → Nat × Nat := unpackForestF 0xb4f02d2c0b47b88e2e234b84e2e134b80e2e03402d0ec948b25100a4fac0a2b0240292e9b5ca6d400a470290c0a3f028ec0a37909724254904a24124900a24024028ce2a488a910094f8453211440252df85c7e14009470250dd838760d0093f70571c154024edaa4c6a9000937024cc092f024ac09275457151545453151445406150140248c084f0212c0847401310044400f10034400b100240210ce9383a4d0083f340f0d034020ecbc582f1400837020cc9a5c26950082f201308044020ac693c1a4c008270208c081f0206c0817041701054041301044040f010340204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 101 bds_5 (dagTraceF m_5 s_5 6 f_5) (cur_5 0) s_5 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_0 : treeBlockF 0 32 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_1 : treeBlockF 32 64 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_2 : treeBlockF 64 96 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_3 : treeBlockF 96 101 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) = true := by decide +kernel
theorem nj_5_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_5_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_5_1 h1 h2)
theorem nj_5_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) i = true := block_join nj_5_1 (fun _ h1 h2 => treeBlockF_at nb_5_2 h1 h2)
theorem nj_5_3 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) i = true := block_join nj_5_2 (fun _ h1 h2 => treeBlockF_at nb_5_3 h1 h2)
theorem nc_5 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 101 (dagTraceF m_5 s_5 6 f_5) cur_5) i = true := nj_5_3
theorem lb_5 : LowerBin m_5 s_5 g_5 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0x6666666666666666
def s_6 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_6 : Nat := 0x6042602064666
def ep_6 : Nat := 0x200424000000420000044600006002200040020000604040206020000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x6666666666666666 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cc_6_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05112881401a005002801400a004e0a7013809c04e02509280920c90248124092049024811448a04406201100860a9680d0001 0x1084c0802203e0f01e0680e05005c2002c0c0140b8098540481e0220d00f0500585c0282a012130080880182400c0a05a5782c2a41594e0a8a10524e82826c0292d0089504a4982324a1105e0742d0361581a0a40c84e0602502a118100840703e0341d0180d8070640302e014168080780203bcf34fe3da5efcd1f67687a924fd1d25e7291f244878723fbf51ddda8deb24675594fa34a5cfe51e682872d93f9049dc144ddf4266e392f6c895b2a49d70246b384f56825a9e11d3e0869883f4801da140dcee0666e82f3101595009c850463601f14c0d85c05c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_6_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b48290520a4130e604c098130260444881102013e11f0380608c0104184300600c00881000100000000000 0x21a2c424508249900901f8263c25c764a8e8091b9ac363506a690d0d0189280302c060594897a892d4f2599c4b13095a592949251904a11493a21253e2467a484e48f9c11d3323664464bc4b82096b002e0c05ac0079780ca50124602270050b022170141e0289c94130162402c 11 2047 5 31 11 2047 19 524287
def cc_6_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cb182304608c118230460806f09e015424248090101200400610c0180208210400800080000000000000000 0xc40b984153001e5f0342e03960172b82a0f01c944b14094358976a12d5e24a0848b482f6805ace0ad9014b18275e04aba08d7010ad81f5a03ab206d580caa8132f025a803c08076822e5013c948b934172509e3103c6205c9c08a39ae46354 11 2047 5 31 11 2047 19 524287
def cc_6_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0130a604c0943282504a08871022044084308200c00800f845d0810c2180208400801000100000000000000 0x7f298fc510fc263c25c774a87409134221f8343a0790857a04ad401567d2a4f8539eca53d14679284ec4f9d49d3a13673264a84b81496b905e710a4e0139bc213703a6d06cd60a9a814980260504260059540a930142404838071981e32834 11 2047 5 31 10 1023 19 524287
def cc_6_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xac148a904e29c1382514a0941282314608c1182304608c0f15e03a1740e81d03a06c41e0300600c008800800 0x2685c870721c2a9c09a685c99072585c95152485c91152402c8f092381c030d21c54030522d3d864ea9936a44d68c5ea2176845c9f16a78569d1566c549814a5c4e9412a4c468d10a303e8b0f6282e560aa24260708a201e860760d3c824d1345c 11 2047 5 31 9 511 18 262143
def cc_6_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01602b0d60ac1582b0560ac139251481901202404618c118230422802f845d0a00c41802084004208010001 0xb0024b9458b8450b714cb6140ac044ad0243a024b0250ad240ac2300313c0303cbf35ebe35abd356bc352bb34eba34ab5346b4342a923e8823db313d7513933135b2131b105aaf056ae04aab046aa03e8c03daa02ea9029a6022a40216d01e280129c054a703ca503ca0054a0054 11 2047 5 31 11 2047 20 1048575
def cc_6_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8205b45815805615605415215015005004c24c04c04c04824614604604604604604604604033c209a080080080080004 0x76a5eea4b5d295ba12973a4ee6495ca91b812162a3e8b47a724b77c94ef12573243b00eb5c1cd50368b0635409b2812cc8148e0294e092941a4c848d5099a81134416680248e071909631d28078209a0b94015370ad6d956da295b251b609f6b93da926b0c4c9b89714922d60bda616b482b67852ce09d9a12b302365842ca06d520d724172d02ac604c1a08b140f4301dc369184d1304a460144 12 4095 5 31 10 1023 19 524287
def cc_6_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4148290520a41292504819012024048090108e1040123040080100184300508a0140280500a014028002800 0x7e83c7e0347d82c7d0240184479a58792500b820018148495a839567b94d7794a82946819453792e151228085e7f85a7f0567c8527c04e7b84d7b03e6583a7a836468327a02e2e02a78826080227801e7781d7612875924580247225c71a54711287092456824 11 2047 5 31 10 1023 20 1048575
def cc_6_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8348690520a41482524a09412825044388110220421841005f0bc11b0284500811001843004108008410001 0x47c112200691c25c8d928468572322a11525c8a12a2b4092206910e04c0192600c1323c8bd1d45a8c22b45d14a1669cf034d8b126b989256a48b13241890a69ec5247c28b111418782f43414a1809cf804d8601f42c0e60a065030316c8152ac09a040290805c83026410132040910001c 11 2047 5 31 11 2047 21 2097151
def cc_6_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x81a7e17c17c07c07c07827807807807617417214384013e13c13a13a03a03a0362341321320301300300300300018000 0xa7259a6a51a395d9f95aa5956a49559794a869463892e16122a405ea385da304e9384aa28467c842a203e6783aa18364c032a102e3202aa08260d022a001e9f81d8f844880349d1389c9341f84c870348fa5c9eb5e9e35a9db569c35290b4e7bb4d5da3d9ba399b235702312293d9a9399a1353c9319985a990569704a96849860467b84186036930353801e15812840448001483034820449583c95034800508101c470289815e979529714e9694d85945779426d13a571369605e9485a940569385293046858459283e6683a920364a0329182e2f02a910260c0229081e7781d 12 4095 5 31 10 1023 20 1048575
def cc_6_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x86086084184051a4e14e04e04a24a048148048046144111a1000e10e00c10c00a10a0081061060060060060022020001 0x128962cc4b365251b20af58c576a02ab3f152998a7424509b8274b1136b102b540156c209d2904ab00233fc10abe07cd303aaf01b27c0caba05c6802aae01307408ab603d3f01d8f82228095160048a0450019ae00c172a08bd4045dac9aecf0d66306ab58351ab92eba89657a4ab56251aa926d50916a62ba81159260aad48546a20bd4805da882754012696085490419901f41c0c9b6054af02628012530172940b8030548001c1409403804003014 12 4095 5 31 11 2047 21 2097151
def cc_6_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08c08c08c08258208207a47817807617607604784414404214204014004003e10ba081080061041040040021001 0x2fc2b97d154be0965ec062f40297825cbb92a03c0a0740480313401892650d3b266859225ac892b5d48f6e64758f236c691ae2c57b122b588156c18a960853b022957f146bc8a15d84faea27b7412eb98969cc076e40337101503808c400d1348a89a25c2682e56d17a8e8bb1e34db79a4db8d16706836d25db612aafc936d64936a24574120948536d2293681453e8a0d9016ac60b351056a3828d4411ac408b3003a8781b1c80785a0244a024a60225281520408099028 12 4095 5 31 11 2047 21 2097151
def cc_6_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x983302604c094320630c608c05e0b014124248090101200384700c1180284500a01402805002404008010001 0xcfa48cda400193c0193cd835ed7b5ad5356d4b52d434ed3b4ad0b46d0342cf25ecea52cc23eba23dce14acd146cc93ebb13dcc92ecc129c7922c6921cb83d2d03919835cb031c0134c6124c813cc713cc6148c513cc394cc3144c2818c2014c0240 11 2047 5 31 10 1023 20 1048575
def cc_6_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01386704c194328240c8090120240480330600b0941280500a0140188300600c0180300600c018009400800 0xcf89a6304b2f8271a424ce31a7710d0b86495c1246e011f6fc8f73046b73232df0af6f456b782adbb152dd0a76e452b7028db7142db09b6604d76a25d7312d3a80eed00676602a0d011d88a267c8d35c6b9ad350d602e6ac1434c8b1a5450d212668c133440819b124 11 2047 5 31 11 2047 21 2097151
def cc_6_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40d05d00d00d00d00d00bc5bc0bc0b42b01b00b00a43a40a40a40a409839809801a01411401010c10c0081041001 0xf025cefa54c023cef028ee824ed25ceca54cd924ec028eb824eaa5cea134d895ce8a5ce82541d024e615ce59540792cf935ef8b52f825ef7a5df6a5cf525af4a56f4255f2a54f1252f0a4eee24aeda46eb242daa3ebaa3de995ae9156e013adf939cc936ba931cc926db1251c82de782ae7029e6828e5026e4825e40242b021d2134e2a34be124e1240c8124c7134 12 4095 6 63 10 1023 20 1048575
def cc_6_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81686d0581b01602c0561ac15817a2e0544a05211e33c0688d01a0286408518a01401883006000600000000 0x1fe2580194400c923f6935f74950424681922c0a57a002b4ff9567f4a93f8539fb29afd13e6dc9d3f24d979264fc12e7dc968f2075f6032fa81504008bce951f3290c5234754ac362511774a8e8828730123aa529ee28cbba547b0143d60918a4a0f3a4c5e12e3a00a1cb048f3a4e799212f0971e4050f1824 11 2047 5 31 10 1023 21 2097151
def cc_6_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe03e00e00d82d41d01d00d00d00d00bc5bc0bc0bc0bc0bc0bc0a85a80a801a4180141140101100100100100100004000 0x2224508849021f124874d421c13000c9300314c8611621745005cd321614c854502114588411420f24c8389003f04c8f117a3b45a8e5166384588cd15a324528c11462e450864d39f834d8ac93a2a24d8a4931dc249684916262428949062324087856a1b156868539fc14d8684fa191398204ca061317044a99a12685013a1304d8481305e0490f81160d0428301060b0408245320714c8104f20313480806201014 12 4095 6 63 11 2047 22 4194303
def cc_6_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa85425b289441601008040200dd653214aa049241206d341a0d068228c86014080241001 0x8e9172402488fc9123e0488f41123a35c8b497228250860172110508c51723725c8d89423505c8d0142221588744d23135c8b09722725085c172100508884ea2f1368b51622c4506009321604c83c1022845889d141a424c8541320e0407084e19b12488452a1c1467084aa2412688049220130 9 511 3 7 11 2047 22 4194303
def cc_6_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408408405d45c05825805615415215205204e24e04e04a24a04a04623a63a03a03a03a0305300300300300018000000 0x99cd7a6435a984d5a60352910d39fb34d6a08f65f2399788d5d623195c52a56149868519fb1418684da4b1351140f65d0399700d45c0319684d1fe1248244d2071447f85225413c94c4d25105c9401424e018934052314588e9141a424c6009003f04c05c1024a25c9249517c1289200a24702496496a5825695c93a5624d864915f724270c8e99c23695457a5215a93c55a4c15292c51a191459184f9b913a9144d9811329104b9f712d1ec0764301990805418011 12 4095 5 31 11 2047 22 4194303
def cc_6_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81686c0d61ac1582a0d40a8140a804e19c1382704838c318211401800f845d0a0140280310600c008800800 0x9f81223a1445e05527915c9dc5727605000c5523a4509c4932702405e09718a13c67c4d0031241405427d4599f11467b35d9e8d567325d9ac96a782569d49567415e9cc5767214e93052a6f1467f450a6e13e6ec4ea6d13660c4ca6c12e9ac4b5650595341447d01d9a806669015068046660389940d26325c9889421d134 11 2047 5 31 11 2047 22 4194303
def cc_6_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80590ec81640aa25406a01500a8050127053419a04912481240900a689300941480a401182842400a0010007823c01e00e0401c 0x8c51629f04ca781029835c5dc9529c028a6c0919f134a60935e6245a5c0aa960266304c1d412c6284f25a13a87c4d9d412ea484884a158aa5166a7451a94d76a4355a8c97aa225da1c9566b25296492a1e24674c8f992232a8455a87155a8053a5214aa7451a00142a684fa9913da544f1bd13aa504da93135a444d189132a404ba6b12d5981654e0512040768f019a380541d0118744d1b114400cd700315ca041401c45ca051704d05ca0452676141a1d17a6c45da30d76643598ccd568b351a28975ea2596a895689251a2057a7415da2053a871499e050a751419604ea1b1367484b991122a1817a8505da101706805913015683052a0814680050 13 8191 6 63 11 2047 22 4194303
def cc_6_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04d0240b200900480240120090043161810c03f21f00f807c03e01f00f802d4160090848020110006082821010608108002000 0x2c025cafc952be128af4490ad024ae4572b81542384b2b7018ad8052eb35eba8d4acf34db34d2ae8346b98d16e525eb90976e325cb7496adb256b68956d7254b4494ad024eb3c936ce23eb348f5c413964c4c5d612db284aac9129b204a2c5126b10496c11245e4484e002daf00aabb029ae80a2b5026ad0096b30242340869045e9cd1763c34dac4d26b0345980d05b024dabc926ae245788906a315aa88566881569cc54688146a845145204dab4126ac04519010631144aa8122a8244a989529813c5dc572791449dc5504d05c070141fe138 13 8191 6 63 11 2047 22 4194303
def cc_6_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9843610fa6ab41a0c26030180c060275309148225108832980c060300f45421100100000 0x2e24a970928b80925be0a2de0496e250b65265ac972cb25163124afc14570092d949d6c242b592e5aa4a2d424969828b4812006910034696625cb2d2a336492be0515b824b1cae58c5517c2595e818ad80a3008c1c527110138b0d27584909c525312121 9 511 3 7 10 1023 21 2097151
def cc_6_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0145280500a014024248090118630441843082104208406d0c09231c4380608c01422800280000000000000 0xc34d3b0c34dbc8d16cd342c2497b0825ac1c95b04252c0c91af2245c088facd23d7704b701129c00495811213980b6ff029bf809494021bf0522fb144be8122f9044bd89700324c00c932f845ebdd16af5456bd114af234eb38d36f324eb40936f323ebc88e6e8232b988c6f114d6e4525a1145bc0506ef04d334124b5045bb810620124b64952ec148b0c492dc234b08492e924cb9c932e2254b304a2c7124b000a2b9024 11 2047 5 31 11 2047 22 4194303
def cc_6_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc5706e05c0b05602a1540a81502a0540a81296504a0370604b09602c048880900200400610c000c00000000 0x190038c7c1a5ec9731c2718d934bd922632523156b18a3506911e6260f31206190b5ec79ad63ad5b1a6a58134eb3da6e3097b174a586a4ac3124de691acf48379a36c0d1ab504f716273889356dc98b8c4a5942425d83dc401ce1e0d4cb06374a34b9d226165230a2896e23cc181460a092d64b9712545f0943364908e05056824 11 2047 5 31 10 1023 21 2097151
def cc_6_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9219019009008e15ba5a05815805425024c24c04a14a04814614604414404404024004004003c205c040040002000000 0xc971774542801533e45ecc11774635dc78d66f5355d0cd474134dd00d173f25ecd09773f24ecf892737242cd49073d15d6f4565aa155cf0546a41499e85073b05d34c164bd055ce81456c04d5501173825ccd897326024630521b114400c95327024b70900032346284f0b0024c9c5709912cc9c93726245cccd772f35acdcd5b35355c5cd3aea342cd097b3325dcc893b0424acc491ad1242cc08fb2f23d7c44f59d1357884b72e129cb4495831213a00b72c02acac0a72a028ca409b28025c9409098021c8c12322044 12 4095 5 31 11 2047 22 4194303
def cc_6_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00ce0a50924192049022891408a041120030003d11d04e027003801c00d046803401a00d001940c006003000c30600204082001 0x1b11447cc8f19f134c648faec2327cc4b692125630d3178450a985635a04cd64102a63497b8d075703ed580c89a05cd3117b3345dd94d7763355be0d3760349d7cd171a341d4496b50259cfc95b33251cfc91b4f245c608faeb232a945667b1516c05375e14ad745275c148d6c51b58145d54511bb1417c84b59e1255b4175550552fc13754049d4c114cf041ce0913362542640a0b0024d44d7b5035dcf8d572f352d3c95b3e255d3893b0824ad3491add242d308fb2f23d7a84b74b129d28495891213a80b749029d200949f021b88d5345138d104d342044b891400335c 13 8191 6 63 11 2047 22 4194303
def cc_6_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf598320e40c4378ae0d82ac3582b0541a8150290d20a41292504a0849082100fa1c02885008110020011801 0x38d45eddd1778e35ede4d778e34ee34d277c342de8d078c25ee2c9778a25cc20966f5255e2494b86251e0c9436324dd009178215d94856633155e045478005d4a416518055dfc1477d35cdecd710204847c110033544000e11003400cd121d1347f88f23a350aa05636f03cdb80c2a82498bc9076c02edac08b7845ddd916b7c456de91577935ede0d777734edd8d371a23ddd48e774235b448c6a71599f05466013ddcc4eb72139dc44e370136db44d76a1347f44c53803dda40e7680353e40c6d6454d9811364250b58d7362038d840d2f625c 11 2047 5 31 11 2047 22 4194303
def cc_6_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc75806f0da2ac5582b0560a83486904e29833026019a2c250490920240404801001082004000400000000000 0x39a45ede11779d35ae70d678e356de0d478e346e6cd176525dd04956f824dea0927a7245c109063c14de98527a51459305051e04de9012ba3049e88123a1046e801179f04449c1077d344decd52f625cb70941fe1388744d2313584400d2aa1499f85050023ce7517b9c45de3515776452e6cd5b8d355e68d3b7634dc788f799239e608d6dd231aa45667d1519904f797139e584d6001314f00f79503ae500e793038e480db91035e400d0ff03100cd700335cb71172f625cd90d72e2254e200a387024d90936d8245e140ab84026 11 2047 5 31 11 2047 22 4194303
def cc_6_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x230841ac62502 0x16b25c47c22204d336629ba1145 5 31 2 3 10 1023 21 2097151
def cur_6 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_6_29 (Nat.sub p 928)) (cc_6_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_6_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_6_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_6_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_6_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_6_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_6_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_6_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_6_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_6_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_6_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_6_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_6_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_6_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_6_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_6_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_6_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_6_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_6_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_6_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_6_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_6_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_6_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_6_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_6_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_6_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_6_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_6_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_6_0 p) (Nat.blt p 32)
def f_6 : Nat → Nat × Nat := unpackForestF 0x1cfa49e7d22f3e5279f28bcf84ae7c24f3e1239f08dcf845e7c22002d3f908bdc845de41ab720d3b90473c8235e409cf204d790075c8039e401c7200db9006bc8034005a5efed3b7f693bfa5edfd2eefe9737f4a5c3828e1c126fe94784055c2026dfd286fe5777f2a3bf85ddfc28802d1f7d6b9b4456dedae6d1157686bdb435dda1a76d0d3768473b4235da09d6d04e768271b4136db81e6dc0c36826bb582edac116d04d368073b4035005a1ecc113536bbb2250d4daaec20e361069a9b49d4da2ea652b53293a9948d4ca36b213359081a9945d581f6ac0cb53289a9849d4c2280293f486bda435dd212b69093b4848da423ed2094e9049748053a402500525e74d7744271a2134ce9a8e841133a69b9d345ce9276749273a2bb9d151ce82ee741440148f9c25cc95ab66c973256ab92a5ec952ee4a93b2548d92a3ec951ee4a4a72524b9282ac9414e4a0a32504d92825c9926e4c9172504800a43c88246441130f6bd8f838c7c1a61ed6b0f6ad8d938c6c9a61ed4b1929187a5ec3d2961e4e7126b189350c481e6240c30f26b87839c3c1a8028fefe69d7f34dc28a4614512fe4bd7f25abf92b60a0a3050497f252bf9235fc8fafe2537f125bf814dfc094014777c948be4a25f2122f90897745ebba2d5ec972ee8ad77452bb91f5dc8e6ee29b77141bb826ddc1040146f76148acdaf566d4ae949959b46b9d26566d16b34bd59a5dacd2e5bc952de2516f124b78145bc092b34b56e250acd2b566956d849d6c242acd2a5a4972d225169124b48145a4092b34a559a4eacd26d668fab347b65a5cb2d2a5664aab325359928b18ae58c552b324d59925b092758490ab32495ea5caf52a57a4a2bd2495982aacc14d660a2b62b95b154ad80c56c052b304d59825acc120028ceac69356345ab124d58916ac09356045004a7d541228e8b354244a3a28d4c9528e6bb47355a392f51c9768e2ad4714ea782653c1028e28d4d828a6c1251c4fa8e27b4b24da581552c09a8e27947136a389ad2448a8e2694712ea380cd1c054012974035da01a8d00976804a34014ea00a4d0017a800bb4005ca00295001468129340050004a3cfc122698b334c519a5aecd2d56792b934a569d8ae4ec142694ab3495e9a4aecd253a70499382409a4a34d24fa6926d3492e9a496cd20666902a00943971af4ca0e2650692e35a9892e4c49425c6ad2e3529711ccb88d65c0732e0350049fcb44d2424b52125690927484936422bd2993c94c9a48456a500b928050908ab49a0624d02921152908a348e972474a92382891c124844fa4226d2112e9080cc84054012771ea488f52247a1223d08905c5e82e2d474d720b8b305c588d12e468942340b91a05082e2b41714a316b905c518bc9b4171422c8b11645082d274169360b49913c5889e2841690a0b4831212682d2043f1421f4811013087c9241656a1c6a10e13082cab4164fa0b2730ac588562842a532152810584e82c26c161320e8b1074508392641c9020b0850584182c200024de09298faa4681ca63ea915f52bd0093c8049a40206201028fa95a7d4ab3fc4b1f52a4fa94e7d4a6bea4f9f526cfa92e7d496bea065f502a009337cca4390d79c86a4e425e7212ebdc519c84b8f58287ac12390969c84ace4255799273cc909c84a8f182878c12390949c849ceea5c7752a3ba0a1dd048e424a721233ae971d74a8eb82875c12390909d44b8ea134720ad390559d04b8e8254720153900a5c8050e595c72caa390099c804ae402400497b66d39c5468d9b426cd25384901b348cd9a3e6cd1eb66579b32b4d99566cca9366539b3294d99466cca13664d9b325cd98196cc0a8024adb1288cb35e659ad356d71ab6a0d585c6ac2832cd59966a4cb34e659a5345161a28a0d124c688263441019668ccb34267d2432c979964a4cb14a66d2032c5199625ccb1296581eb2c0c40124eb8b4e5c5a12e2969714acc813c5c51b31c4f17146ac61485c4af3144f1712b4b8956610a630851184030c20145c4a92e253971294c02405c4a32f45717a2a8bd12c5e80c2f405171284bba5c5dd2a2e24f97127ab892e5c496ae20657102a009235a1a4ad0d15684bab42555a124ad091568292b414500427ab69655b4a2ad95e56caeab61595b09cad84656c1f2b60d95b05cad82656c0f00212d506baa83515412eaa09455049aa8245540aeaa05455009ca804900423a7e9653f4a2a605c4fcab2941713f2aa9f85e4fc2ea7e1393f08c9f83e4fc1b27e0b93f04c9f81e4fc0e80210d326bc9935a4c9ab2724e139268993524c91ca648d532272991354c82d2641580107e9095e484a92425392129a9085e4a81e2540d1210b490856484292421192107c90836484172420992103c0083b47c222171790b8b48ca5c46528232571192a085c5642e29216935144b88a25442d20a165350b2828834842c2f21c1310b0a48583e42c1c8020dcef2b48405c3bcab20c130ef28c8204c3bca2a04120ef0bc8001c3bc2d1de158fa0787d0343e8161f4090ef0a47784e3bc269de0f8ef06c7782e3c92c1e4940ef04c7781e3bc0e8020ccde4bc759283ac921bc968de4ac6f252379271bc928de48c70a5c3852a1c24a0e12486f242378949bc4940105e6295a314ab18a528c528c6293e3149e98a178d40986a0443142d18a158d0058680243142918a138c5094628463142118a0d8c505c63a5831d2818a098c503c0082b301a4180d10c0290601442a5af152d68a96ac54b522a5a7152d28b68b05b4502d8a616c500a968c54b422a49e9524c4a90b4582502a42b152128ac480562302a4231520b8a90520082729c1e10c4d8a5078431352182f10c174860b8500542182d10c158860aa4e0262182a13217099038430522182712a170950a84304a2182311c1708e0a84702c2381211c070860844303e2181e90c0b88604c4301e21c2a10c074010463695e2089e1044d06d2b4369561f8a60fc5106d2a43694e1b4a50da5186d2843ba5c1dd2a0da4f86d274369361b4990da1786d0a43684e1b4210da0e86d06c0081f150970a84b4540bc2a05a1502b0ca0f0650682a052150270be1705f0a82f83c17c1a0a81285408c2a0421501f0a80e85406c2b85c15c2a0a80c85404c2a01e0040d85e9782f4b42813c0bd2c85e9604d0b817a560bd290944f02f4a217a50119ae08cd502f49c17a4a0fe2c07f1403f4981fa400fc2605e9182f4841d25c0e92a0740902f47c17a3a0d1ac068d40346901a3400bd1b05e8c8314a01781e0bc0c80205c022bc01152008a700450802274011360992804c0b00224c1202c008928041781e0980f0440781e03c0d0020b40e0500082b0041480209c0104a0582002c0c00208c0885c0442a0220f0110680104203c140040f802074010360202e0101500809804044008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 937 bds_6 (dagTraceF m_6 s_6 7 f_6) (cur_6 0) s_6 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_0 : treeBlockF 0 32 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_1 : treeBlockF 32 64 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_2 : treeBlockF 64 96 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_3 : treeBlockF 96 128 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_4 : treeBlockF 128 160 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_5 : treeBlockF 160 192 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_6 : treeBlockF 192 224 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_7 : treeBlockF 224 256 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_8 : treeBlockF 256 288 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_9 : treeBlockF 288 320 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_10 : treeBlockF 320 352 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_11 : treeBlockF 352 384 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_12 : treeBlockF 384 416 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_13 : treeBlockF 416 448 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_14 : treeBlockF 448 480 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_15 : treeBlockF 480 512 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_16 : treeBlockF 512 544 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_17 : treeBlockF 544 576 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_18 : treeBlockF 576 608 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_19 : treeBlockF 608 640 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_20 : treeBlockF 640 672 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_21 : treeBlockF 672 704 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_22 : treeBlockF 704 736 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_23 : treeBlockF 736 768 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_24 : treeBlockF 768 800 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_25 : treeBlockF 800 832 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_26 : treeBlockF 832 864 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_27 : treeBlockF 864 896 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_28 : treeBlockF 896 928 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_29 : treeBlockF 928 937 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) = true := by decide +kernel
theorem nj_6_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_6_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_6_1 h1 h2)
theorem nj_6_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_1 (fun _ h1 h2 => treeBlockF_at nb_6_2 h1 h2)
theorem nj_6_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_2 (fun _ h1 h2 => treeBlockF_at nb_6_3 h1 h2)
theorem nj_6_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_3 (fun _ h1 h2 => treeBlockF_at nb_6_4 h1 h2)
theorem nj_6_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_4 (fun _ h1 h2 => treeBlockF_at nb_6_5 h1 h2)
theorem nj_6_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_5 (fun _ h1 h2 => treeBlockF_at nb_6_6 h1 h2)
theorem nj_6_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_6 (fun _ h1 h2 => treeBlockF_at nb_6_7 h1 h2)
theorem nj_6_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_7 (fun _ h1 h2 => treeBlockF_at nb_6_8 h1 h2)
theorem nj_6_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_8 (fun _ h1 h2 => treeBlockF_at nb_6_9 h1 h2)
theorem nj_6_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_9 (fun _ h1 h2 => treeBlockF_at nb_6_10 h1 h2)
theorem nj_6_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_10 (fun _ h1 h2 => treeBlockF_at nb_6_11 h1 h2)
theorem nj_6_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_11 (fun _ h1 h2 => treeBlockF_at nb_6_12 h1 h2)
theorem nj_6_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_12 (fun _ h1 h2 => treeBlockF_at nb_6_13 h1 h2)
theorem nj_6_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_13 (fun _ h1 h2 => treeBlockF_at nb_6_14 h1 h2)
theorem nj_6_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_14 (fun _ h1 h2 => treeBlockF_at nb_6_15 h1 h2)
theorem nj_6_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_15 (fun _ h1 h2 => treeBlockF_at nb_6_16 h1 h2)
theorem nj_6_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_16 (fun _ h1 h2 => treeBlockF_at nb_6_17 h1 h2)
theorem nj_6_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_17 (fun _ h1 h2 => treeBlockF_at nb_6_18 h1 h2)
theorem nj_6_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_18 (fun _ h1 h2 => treeBlockF_at nb_6_19 h1 h2)
theorem nj_6_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_19 (fun _ h1 h2 => treeBlockF_at nb_6_20 h1 h2)
theorem nj_6_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_20 (fun _ h1 h2 => treeBlockF_at nb_6_21 h1 h2)
theorem nj_6_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_21 (fun _ h1 h2 => treeBlockF_at nb_6_22 h1 h2)
theorem nj_6_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_22 (fun _ h1 h2 => treeBlockF_at nb_6_23 h1 h2)
theorem nj_6_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_23 (fun _ h1 h2 => treeBlockF_at nb_6_24 h1 h2)
theorem nj_6_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_24 (fun _ h1 h2 => treeBlockF_at nb_6_25 h1 h2)
theorem nj_6_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_25 (fun _ h1 h2 => treeBlockF_at nb_6_26 h1 h2)
theorem nj_6_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_26 (fun _ h1 h2 => treeBlockF_at nb_6_27 h1 h2)
theorem nj_6_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_27 (fun _ h1 h2 => treeBlockF_at nb_6_28 h1 h2)
theorem nj_6_29 : ∀ i, 0 ≤ i → i < 937 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := block_join nj_6_28 (fun _ h1 h2 => treeBlockF_at nb_6_29 h1 h2)
theorem nc_6 : ∀ i, 0 ≤ i → i < 937 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 937 (dagTraceF m_6 s_6 7 f_6) cur_6) i = true := nj_6_29
theorem lb_6 : LowerBin m_6 s_6 g_6 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xc3c3c3c3c3c3c3c3
def s_7 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_7 : Nat := 0x1030103030343c3
def ep_7 : Nat := 0x20042c000000000000040c00002000200000080000000000000000000000000000000000100010000004000
theorem epk_7 : ep_7 = edgePack 0xc3c3c3c3c3c3c3c3 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x6c761a1d06834191c84da61219040a00f16934182b1582843201 0xa244a2448028793e7132612a492620191011624452304020413449443830283c22441244aa4d9a4a92468a456a44593a313618190811001f 9 511 4 15 10 1023 16 65535
def f_7 : Nat → Nat × Nat := unpackForestF 0x326d2440c941918322c028727ce4c832232440a74a8c0ea22134386014d8a1e124408322910208801f 5 10
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 22 bds_7 (dagTraceF m_7 s_7 5 f_7) (cur_7 0) s_7 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 22 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 22 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 22 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 22 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0x3333cccc3333cccc
def s_8 : List Nat := [0x1111444411114444, 0xcccc0000cccc, 0x3030c0c03030c0c, 0x3300cc003300cc, 0x3333cccc]
def g_8 : Nat := 0x1113040c131344cc
def ep_8 : Nat := 0x20040c0000000000000000000020008000000880002040c0202000000000000000000001110040010104400
theorem epk_8 : ep_8 = edgePack 0x3333cccc3333cccc g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x3333cccc3333cccc &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cc_8_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806c03601b00c066003001782bc05d06e81740b615b02d816c0b605b02b895c0ac0d602b01502a60d3029034809e1ab900d4001 0x5092813a4604c8f8122320461281084603e0f80f03203a0a80e0260080680d8160321300c01c02c0a00a04c0261100805c01e1500704c01a110018240120f00403400a0d00282400c4d0020440060503235a0c6d582e25e0b69482d24a0b09182b95a0aa5582914e0a25082813a09e4d80512d0044a8269260964942305e086168200560741481c04e06e1341904c060128150460521140d04402e1080a83e0240e8088360180c80582e0140b40381e004076c3b4faecd2eb6b47a80d0e9ba4fa5892e8724a9f891e6124696290e4f23f91a8ee3ca378668cdfd14f7ce52de594776250dcf13f6fe4ed9e9376184cd7492f58c4ad541274e248d3204f4a612d1d04740610cea83f3780ecc78372e40ccad82f2740ac8c8271e608c6501f11c06c3281700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_8_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0c0c09d988a818080808064605958585150502d1a18181818111010090801 0xfc267c113d079e034ec166651392718844d9256a91b42759936c4225c912f4996a40b0203e0f2b060c84c100e4a91220990024 8 255 3 7 10 1023 17 131071
def cc_8_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x88425d8e16cb6194ba58a893298419c8c4592c1289041201008040120804012080400400 0xbc5131344c0952f944ba112082472092c94c660f118448e0511024ac571083440092a1343e11298345611160143a110b01438110d8449c0b2602c949524a489091238488a1322044849120950 9 511 3 7 10 1023 18 262143
def cc_8_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8390320640c8178ee0dc0b43682d05a0ac5582b0541a81502815009c338260ca19025688106508210001000 0xfe4d1f1263da407a098d2051dc123a34873680e04b1b922369506b058d25000c160182c8d6b518d5a192f42a5a834ad00949f9273ea4a7948cf0909d91f3aa3a7246ce28c9bcad361566625c0e4b5a825340466705c160b59c0f330194d02496044d82614044604989413108221a83c27068c28d1851a2f034 11 2047 5 31 10 1023 19 524287
def cc_8_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xec2e81e80e02e00e00e00dc1dc0dc0d81d80b88b02b00a822a02802412402402402402401051001000c10c00c0003000 0x5024a9f48c100d0241e0301c950492a09269254ca46982752e4da581d4a0369303c0c048241e0b01c190986211321ad63356c14bd8094afd255f246bd2957651ae8975c92d6624a0448ad82f5985ab20ad5a14ab0275484aa808d4610a881f5083d9e0793a0ea701b4d83592069220ca4013330258f03c04075b8a245b488a68912922212243844842b9044f2049a36924 12 4095 6 63 10 1023 19 524287
def cc_8_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x81bc9d2d3612e570b8552a1509a41a010080401588440200ac5028140a0500c040040000 0x1784d1fc264b8249626830052540a5e13453099280924c1a270144c04970922dd225a83cb406940962652a4215cb109960112bc1e570346d0488e071fc9a0c038ab079540d0b00e5385ca60a94a0f2901a04034 9 511 3 7 10 1023 19 524287
def cc_8_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b06e4d83a0b30e60cc198330622c41807005c2b43682d056237c680b1160206384700c118011010801 0x1be57378aa6e93cdc268f4130e4963481477049aa57350aa4385cd0268f40d1ac0a6613c77079e4d6bc5ab7825aee4adce57b98ad72156e12a5c053b6ca56d146d9285b04fb5c9d6b136d32651e4b82896e905ad10ad9e13b38216683acb06d740aae414b38260a042ce05a400ad003cc9069869331c2e4c854c4469888d315a261a54c228908111c0124c034 11 2047 5 31 10 1023 19 524287
def cc_8_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198330660b8b702d0da0b41682c0a9850088d009e1344680c09802c2580b00870c21802084008000800000 0x7f85c7f0547e82c7e0247d81c01834018148c35a8bb568b34e8a3427c13d7a13a89136881358705e8685a85056820528184e8104a800467d0427c83e7c03d7b82e4882a7b026060227a81e7a01d77a447514c729441d9242f13c77a442e95c75a3475a3476b48763447525474a48742441d948438442092c72a447193c71134 11 2047 5 31 10 1023 20 1048575
def cc_8_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01802e15a1b02870e11c0380700c11802c2580a094020440080100184300600c01803001282004008000800 0x8f2408ea300193c0183c9c35e9bb5a993569835296b4e9634a9534694b429425a92a568d23e7aa3d9213d6b939391359193191129901218f84a8e0468d83e7c83d8d82e8d02989022880216581e2781285854878348ab54808348983c8883c87a48862448625485a488484c840448383c8302c8282480a40 11 2047 5 31 10 1023 20 1048575
def cc_8_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190310e20578a8140a4248090120240388700c1180300508a0140242388700e01c02882184004208000800 0xb020ad35aacb56ac34eaab42aa14aa9146a893ea813d8d1357a1326692e28122a785ea705aa6056a3852a204ea084aa00469f8429f0368d0359e82e4e82a9e026090229d81e7a01d9ca449335498a309b35c9ab509a15c9995098a3c93a34979389713495a4c8e8448f02493a5093248042343b8246601c0413c90954 11 2047 5 31 10 1023 20 1048575
def cc_8_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4588300b18600b0950aa054098920a40442804f09a2340680b11602c0580b00c5180300318600c008800800 0xaf9540493404a30b8b5ab8356b7a5eb625ab5256b4a52b424eb3a4ab3246b0a429da3e7c23db0139af1313b12dae929ae12569921a883aa80398d8367c0318d8269f0259c85ca684495834abb54ab1347d814a9a40898248883498a489ca4498a58a6a44a584ca504493834a482ca4024a3138a29347d838a182ca102495a4c 11 2047 5 31 10 1023 20 1048575
def cc_8_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190320586a8548690520a41406804e13f0688d01622c0580911201c4304600a1140280500a014001400000 0xc084cc003cbf834bf02cbe824be01c1c9383f934018441602001814c735ac6b56bc94db994ac5946c49456712e28922c285ec205ac1056bd852bd04ebc84dbc03e9f83abb8367d032bb02e5182aba8260b822ba01eb981db5b5483a3483a4886244b7128b692486254b5a4887a3c80a3cb2a5cb2254b1928b11248f024 11 2047 5 31 10 1023 20 1048575
def cc_8_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40e40d44d40cc2cc0c42c40c40c40bc2bc0b42b01224200182180141140101100100100043040040001000000000 0x19e24ace92354c0ab3804c311443480a0c4d017803195350ca02e00c933240480304cdca2f6e116b668adae452d69ad6acd5b2069d7434dd492d69895b4a49da424dd092659c9265448ba0242cf920e6c9033429adb1493c8a2e645073027b97135cb02d64c15b2209d7a04dc881f6400e71606589031a90154700997603468016c402660c113180998a04cc412a61c9230c48983244 12 4095 6 63 11 2047 21 2097151
def cc_8_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b81be3606c0c89712e05c0b81702644c09813026034c680d01622c048890120186284500a014018820802 0xea35ae9b56e915ae8156e714ee694dc8145b9942aa13a8f9365e92a35126e505ee485ae4056e1852e1046c8045e083ea083ae003681032df82e5482adf02618022de81eb981ddda48dd244d1a3ccf230dba5cdb250da95cda150d6344d9238d8a34d8138d7934ca834d6350d3a44d524ccf240d1b58d4350d3a4480a4cd1a4ad124695a4ca98388f024 11 2047 5 31 10 1023 20 1048575
def cc_8_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1e85e80e80e80e80e41e40c484604404404014003c13c0342301300300243240240240240240240105082041040001 0x77c911e024c7789007a04c34007054010764511dc14a76c519da13e7604c9d703e1500c9cf02a64809a0245a805159fe35e7ecd69fa3567d4d49bd34e5e4d35f425a7c09592d23d7bc8e5ee2355848c5ed14d7ac5147e13d7a84e9e91397884e1e11367744d5d61343644c5ce04a734125910465e4105910367080d4cf01e1480497c014744571cf1346300d18a044730921cb2445f0121ac04471c0f1c60347140b1c40244ac931012403ec0a018018 12 4095 6 63 11 2047 22 4194303
def cc_8_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8240200f274ba1d0e87431564a9542a10a80401e4f06a30948a0492412082400b0080000 0x605a43e495200490ffa447f49c3f84d1f1488fca387e11a3ee4e1f6268ca8347989c3b84d1e5250f9b447c9263e2911e4250ed924065a23c64e1ec0803f93478d22032531e5468f2a347a1a53ced19e6494f22460d09ebc64d439498c9024 9 511 3 7 10 1023 21 2097151
def cc_8_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204101e0ae827403a01d00e807403419a00d006803011800c006003001800ac55602b01484a4052029013061220410008000000 0x10f04c8742220e0f216059060244c52521891a190990c04485c1e42c0d06d0490281c8512542691a050950904683c2641c1120d079060340ec1641492a0948d0304481416006052386b51b3568c0aec0856a342ad191558c42f4601762f09d1704d8ac2638612a2a08d14845894222f610a2407d1083d8801e28e0ea1f06d0e03586c1a2080ca1a05d0a82d8441615a0aa1004d058258201207408a0703d0201d605a23d0521f3488f3938 13 8191 6 63 10 1023 21 2097151
def cc_8_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609229018e153e5204854803e53e03833803613223013002652602602222201661601601600e40e00e00e0045002000 0x23f24a8f89180335c00c1723b45e81d1765235d7ecd65b3355944d465025d5b09653225593c9464e24a93491a4c15e9245764215c3985648315590454a401518f45423c05e8c41763c04e8ec126340428c8105d003a64c0d8d101e15404a2d04c8a0112390348500b20a0248dc1722c03c89c0d21302c8240923505c8980d21201c8cc1710f2484e4910030546b01122303c8780d21902c83c0922d24a8b09198104c8880f21d0348600b20e0248180722824a89c91a0604a89811a2304c8881112703485c0b20d0244c49290c246 12 4095 5 31 11 2047 22 4194303
def cc_8_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d0371ee0dc1a8b506a0d41a06e329a50098530260444788e09c0380510a01402804849012005000400000 0x25e2712e9345f01c4b69325a480238206042635811107078938340ec160da092636b531356984af4c05763b2ab02152748a532c518d225c2b92297c2b4761565c09ce484a9642330810a5807ca703a95c1b21a0ca5605c5982a9541308608a5403d0201d6541a4905723f2a12394c8f8a0082d724b4912524421c220ac042462892414a91ca348a4ea4426c2b03a90c1b3a20a99404c4215c 11 2047 5 31 10 1023 21 2097151
def cc_8_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40a40a409a59629419409218c38c08a18818804de4c04c04a14814614604224014003c23c03c009a080080061041002 0xa005727f1549f84b27d0189f0050160281dc092780249e01127915400c4d27703400c4900903ca9cd6aa6356a94d3aa23429d88f67423aa808da9e235a7057a9b15da605729615aa5055a93155a2c55288152a1c53a8414aa0451a7b1429e84fa7613d9d44ba7412d5780f52003534c076730199c80540c0118dc9123935c4e49113124a4309190f35c4c4d350c34595117a3045d6e4d36703499bcd15f53419b896a6d2564e09366c24a9ac9266a2489a491a6824599c9116924121853666149994514e114198416a600598f015a300518f011a5f0458d41123305421057041150 12 4095 5 31 11 2047 22 4194303
def cc_8_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xe97434791c8642e570b0d82671288406010080389c068301808440201004420088040000 0x5185529f2794ca54a7524218912972a94d24aa652352e5510c4a94aa48a41225145727927949024a0d2251c0929149548246a3d1f51a8ca7925b4612557c16a420968a2b94493ca18ae50a5528348941240 9 511 4 15 10 1023 21 2097151
def cc_8_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4178af05e0bc1782f0583b0160291d20a41482714e09c130650c81901200cc142204384608a104808000800 0x98a3cac91a574932b90995c040ab89256c0a2b504959250ac52455c900032780193cb01af57ed6abe6ad5eb52af1a7576d2ab768d5a342acd2d56095aab47d3aa3dabca555a51aac27d3d13dab0975564a6a02454f121aa81e93a0e47206b54831a54aa53a4d29929948144a3caa5065128e08952354a34aa5044d2a30695093c 11 2047 5 31 10 1023 21 2097151
def cc_8_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3b83516a0c8790320640c81712e0582ac358291520a03402804c298120a30c601f8380700e01c038022802 0xa849253e4d2dd0696da544c524586912d92996c144b5c0c5ac051314b16a244ac89a5a25227e2715d24cb340c5980528a2b94b9540201a5d0d6ae76ad7334eb89a15c292adf48d6f23eb711ed568d6744656d15eb54ad5a655ad22a56814eb3ca559c51acb28565136aac9ad924ba7425ab003d4881a9ae076c80336381504808d8ad22c468961a44b0824582112b16a898a30 11 2047 5 31 10 1023 21 2097151
def cc_8_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4ba83506a0c8790320640c81902d2d81b01602c0542a0540280500908568a00e3182300600c00c608810001 0x30249980a44a751e6000a2ff0494123cbf0145f6092f84b97ba54ab8925ec0a2f50483b824bc5255e091a772780b12cbb1255d691add0533b821c2dad614d5b094bd82a5ac0d2b5fc94afd49d7d24abe5235e890ac947d3b23db789d5b84e6ac26d3b131ab0935944947605b7982abc814dde0a2ee04d76825ba812122086c32b96d94cb50a25744d2e56a972234b8c1a5a29327e24970240 11 2047 5 31 10 1023 21 2097151
def cc_8_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xe85c0b80700e01c0380684c8590320621c4188300e00c01518ee1441c6288500a014010c2000200000000000 0xc49319018c644b069014c6c92b1a246c644eb18136c3c1301801cc448d311234c50d2b13346c4892b10246c3c4f70e135cf116b3b456ce8d6b38356c889371e24acd891b34245cbc57b2c15aca855b24152c8c53b2214dc844facb13ac804da7b132c7c4bb1e12d3640771d01ac7006717018c5805b15015c3405017011c10d5289234bc40e2ec034c20922f0028bac0928924843091308354c1c0a30602443095304248 11 2047 5 31 11 2047 22 4194303
def cc_8_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8821e98e04682301170490a48020110007043801c00e007002841400a004042000e087003801c00e0070010a0800010000000000 0xd0092b3f2467b00f41e035de517b7845adcd15b70452d44d3b1f34ddb896b69256da093b6724dd90932fa249adc91762242d7c90757240d5856b53156d4853b2314dd484fb51139cd84cb34131b7c4aaad126d3413b4c04dd18130a90491e411742042d041073e0407ac0f5970352f806458011ccc51314014ce4d1313014c6c06312014c4405339344cc85332b144c6806310014cdc53318018cd45330e014cccd2332254cc492330244cb80632d014cac9132913cca04d32712cc980632501400c5130f014 13 8191 6 63 11 2047 22 4194303
def cc_8_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x94c8641198c46222df68b4192b354a8540a04ca0ce470349a0d0611b0c06029098080000 0x28348941a44d64926b25135e49baea4ad71236b69175a4897012ad609369213348059aab50d50a268e0f0034980194cd3ca2058d3350299a71401fca20b204348069a4034d2ca569451b49095a38461641d3ae0db44489a2a4cd0d200f4131ec29818844 9 511 3 7 10 1023 21 2097151
def cc_8_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8dc2e170b851a653094ca2510580401d6e86630580b9589fcc66030180a442120804004 0x6d88d37e689b5a54df5246f89137b091bd044d991e6ba8c283489bba5cdd9286d4913750b9ba050dc91c6e28d355269b7a4cd75206961334008141a44db11a506d03666b1b6b50dada66d4d1354289a503ccfc1850493350099a2840d99256ca91b4f079a2030d8d2a5749334e099a1840d852e6c0952e027157124 9 511 3 7 10 1023 21 2097151
def cc_8_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb1f03c1780ec3b9360ec0d43a0730e41c8190320640acf582b0541a815028148490120211c207c4f81e081e 0xeb8d7bad35aeb0d5ba7352e08d3b2234de9896ba3256af08f7a2239e848d6f4231e5452b94149d4851b22141d484db871357b4135980451f80f7a0039e7c0d4a3031e68d137e15cdb05339a344e5c9139314ce3051327124e5c91337134cd45136c234df8d1393254e4892391244c9c52390048e3c1138c244e284f389134ae8932822401e81302c0409f84a386028e14090180181a405039120e7516b9c456e6cd6b99356e6096b96256e5493b9424dd449171e242b848eaaf236e3857b8d15ae2c55b88152e1c51b51145e104facf13ae0c4da84132e084bb1e12d2fc0a45a02136c07781019e0005430011 11 2047 5 31 11 2047 22 4194303
def cc_8_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01a0330e22c4178af05e0ac9582a0d40a426f0d01a028650090920240480900660c01803002204008000800 0xac89a2629290c48ddc15ca249e2629290c48ddc14dedca280649041241e4b5af1dab780977b44b5e2a56f0d2af8257bc02bbdf94ee20a577c51b24285de93eef09ef764f2d2275dd136ee49af6c4d288265da92eed0969800a45b0427081decc0cf640543a023d2a54ec12475e913a448999b4cead1c7548d355269d4838ea01a74a933a44880c84c 11 2047 5 31 10 1023 21 2097151
def cc_8_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9219018c28c08c08a18a072c7017006c26c06a16246016006006005a321d2001e11e01a21a0181180142121047002000 0xf7c913d413ca5d14308248f680d30834ea40d0bdb23dda88d7d914ef6050bd413ef084f79712ad50498ef01d1b8057d5124f54493d3024f4c0d00335cf588d3d4144f480d00315cf38133cd0441b4093d045eed5177e635deb4d6773355f8cd47e225dc14966be255f84947e024df7892bdd246f70917d7244f4457bc115df4453bd0149f1450bc3141e584eb53136f3c174b305920c157cc0513b80746c015f284d3c815cf08533c615cf10573b7134db08d333348df8d13c2254a74922c324411c1208704400c553b8134 12 4095 5 31 11 2047 22 4194303
def cc_8_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xba1dd02e035865f3af01702b805c02b0d502a41500a8013829424a025011848c0460200d00019a0a085002800830400104002000 0x1082983080602f8083d30347fa294ff0519fb0253d204648607c17c0c9f622f3c045d6f269b0c8d2a189a4c3034885e68d0b8d16169a23a73418564bb0a096a1292b4232558384a8b009360c92541824982c49104c91a09122c112445fc482fd4569fa0acbd11567802a2f44519f98a288604d814095024126030243ff0467fc08afec110568208c10190b8022f7c511fb9a23c61447ec088f10551ef922327138506488fc4931f812028913c564268fac0f1f501a03b02c7f26b4fe0d59fa92f3f425d7a04aaed0949cc1253562467e62acf40555f90a738d14a7de28ccb0509f709f2d513a7da26ca584c9f60973b412d1e005a1bc0947300ebe90197d002a10c045ed92a3551347ca070f900d14b92a3df244 13 8191 6 63 11 2047 23 8388607
def cc_8_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4372ab6a0a463684a10751d07056658142501314c12148120318c0300c0288a0244901c8701c007 0xc40190c2023088d3a109a6b6b23d84047507c8da0f11ac1d2347a826cf7c4d60681d402036186032180045b611a41b348834688f089516192240c04880208905cd514512e29a24d26249443091a0b922b6c2347848a8a74d720a91c4142348160710000d0989a690c34581c4690388d2081a440f34481a4a90309220592208704481049501c91a0189a4031247a604811cd320291c4042348042a90044e20009a3d2034 10 1023 4 15 11 2047 23 8388607
def cc_8_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0640b201900c806402f8b742ba05d02b8cc665632b014848874209824b82503280130468c34018086183001020800400182003 0x21f92543e2468782b90ec5507d89643a0188720284048c0ab01c43624a86a48c5584a4ce090ae30295460431e0d6a3b9ab45734d8a86951d4d1a399a2c7125e8e04bb1b49723392d4652568c84ab1809522c92945824e8ae49b1588fa2a11eae2139544262bd04b62889545012989a25112849a24892c461244f62425540e48a01896102d8820551000a61e81443802686e04b0d00907d010b7e3448404a906c9220a92241004880a0890a892a1392333335c83e4890688e20a11a3d613481e0710100d20f12242c23d8524750988da1211ac1d2347ee274f584d86280c8620116d8468a29152161aa3c22446d84690a8d22149a23c2254790489020121fe8223d51247946b909c8e21311a3d414480e070ff00d2121a24172486d8468f5449207014403024 13 8191 6 63 11 2047 23 8388607
def cc_8_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x80402010080359a0c96432174b85c25520904820900802e9289048160a05028140140000 0x8be9722f23c8ba4a22e1248b60a22d0240069122aa540068d229a5c8a4951571248860a21d02489e92a27246898572259544fc4b221018872051412305c84e22424a88e919721296b048622a5c888952219288844908f024 9 511 3 7 10 1023 22 4194303
def cc_8_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a18a08a08a08a05f65264664604224204014003a33053003002c22c02c02c02c02c02252201c3106100100100008000 0x192648b45e9148b521515a4222947e34e8ac69b20c96a4012b47f24e8b049b1fc8fa3f11cc752328e64631f4535678a4ab71458f82831ec134a082492a0458f40831989523911a44f1288902490fc0a21b01246e24c8c44891384a22389243e02886a0491849523b12647424c8dc4a91c89208612246c2548a62511304922281443c0248de4951b891a3612a46b1288d42491a40a23401210c2548cc4911889122f92e45523c8a425112c4922201443b0248c649518891a2a91d4612365ca252a90484ab814915021 12 4095 5 31 11 2047 23 8388607
def cc_8_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf588b00de1b8360ac0561ac148a80d0088d10220440880658c016124448090120240290310600c018011001 0x25835e95ed6a57356952d4a4934e8aed365425a94a95a4da4a9349263fa468ae9063fa369268d55e13d9484e6509355964c57312954a4849683d9400e64f83527e0c4ac02922c0864b3548bc8d24c2488ec8d23a2448bc92086244930d508625492c9223923c8be972362544fc4a1571241f60a08f02493ad6a4e356936d3a4d34d8fcd162a34293297a4ba5a92a95a4a25292691a3f2459248fa2a23d5f44b648929920495421212ce0b64782991c0948102191891240a542628c24495c9105424385c90c14098a389048d241350902d2001a4c 11 2047 5 31 10 1023 22 4194303
def cc_8_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xb05586a0d40a8148680d00985302604c09808d4e19c0304600c0180300394700e01c020c4008010008c10001 0x97e9725ba3c21891001a5496ed5001a3421891a5ba45978d765c35a980d5a5f35597a97a5e25d97693a4a24a97491a2ca429728fa5c23d96c8f17f12d96a4a65a125510484b482d9660a65902520808653a5426292246244262962532449048d2569389584d2558389540d24625c94e932532445748f25183c9440c095a3c 11 2047 5 31 10 1023 22 4194303
def cc_8_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8153063991c08e047023811c08e0411a081001762bb01d80ec07603615a82c836403105880c40620310160ab000358100002000 0x9c04a26f8246d89124c3498c4d067124e9b493670a3e9bc8ca6e94d6d4515cd129672484f982d34e0966da5c9b49326c9289b04926b8289ac091ed024610d31e13407b24d26a0489a61116a1449a24f26813499e06267014562d71ec2447845314814429a1109335c99097263a5098c572629509f6d3e7c34e96cd367ba4f9ec92e78a479d890e7523f9cc8f67223b9c68de6e2359aa8ce6914f99a52e6614799650e1293f8384f5fc13b7ba4ddeb93578e4cdd192f7324adb492767048e6504f99212e6204798610d3683f4c40ed2683746c0ccf802f3a60acd302731a08c7881f18c06c460170c604e60a5c 13 8191 6 63 10 1023 22 4194303
def cc_8_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x920c80514c8804402200e0c6433009800c006003001314902480240110450e280101080040020004302000820010000000000000 0x9c92a127034a068bd2e5176869aecaf35990a6ab420d46831a6d05345a084bd2f4976821274fb24aa064933e0922601214be24194a47d2708ea4011b477232a002bab545655f0aacff15184629af7051585096ae712956024aa984867f02e94e0592640ab3f4144b801695902924a04a45c0848612713124d9304753e88d984096cf9125930691368d02709224a62449026b93d45727a0a84f305c9e40a13808d26f91a4de3449b4499188912780944ef1249dc0513b4092759ae4e22449d269d3a0d367111b4e52356d627b39c4d6729224e223c 13 8191 6 63 11 2047 23 8388607
def cc_8_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023810858404201f08f807a0bc05e00f00721b901c80e012339004800400200100050c28012087083021410a00500106002 0x11989528f89451e124a3a051470091841aa304254a340514640927c92a2951542d64a94504a28989210b054a5669f4a8d2e949a3d243439f648f48c91a7c122d2223fa424774808de8d919c2814f7f2296f7851de48a1ba613f736276db84dd9d099d1812fa2e25745849e8a891a6e04f4c609693811d1c0219f403f3a80766a40dcc7019d1202fa2205744009e878118f201f19003623405c32009c8c2448d86a92088d28609c50b134a140714240d28392446c4509304b000cd700192e2c3254a040b14041514b8aa2b2134 13 8191 6 63 11 2047 23 8388607
def cc_8_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60da06d01641b205902c810197e0bd09e02ec17213805b82d42680b3048c43c21e00e047003801c00e0048a0c60600108002000 0x9ca48917cd71450ae53145e9788bb4fcd769f1aac8b34da7a6934f0d16549a0d3625aa6a4b341095a5e128d04246a6848b48c912158aebe015558029b4ec5269d0a2ad214127009b4e41269c0229470419824892dcd525f92a4b72488bc4713e89523912013123c5122793e4d514e91810703c21e4614d8d7a9a9aecfb356a066ab3e0d525c1a94a834e93a69520cd1a3c1a1534256a064ab4cc93a4b9255322468ce4854c48fa5c11eb0b13d5d0272acc4d553898b0512da602534bc4954b09097103d2b40724a00d48c01896c02da5c0534b409486810cda2549b64893949127591a528138a4e2694980e29281a4b734e26269b3688f67291abc213d7be26b260d524b12a4fa254 13 8191 6 63 11 2047 23 8388607
def cc_8_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x940461230118080340020010007823c01e00dc56e03509a80d406a0350180ac005c12e01700b805c02819400a005002410144002 0x2af9a6d5e34526249443091aac1a655c238ab6468d544d2a701c547034ab069555cd1a941254d924664e4795544a2aa09254d028a8c04949c52a6c0a3550238a9e4695384e2a689a195034a4c49535c91aa192617c23ca92251520492a3814546024a86695508d1a928a54d6146ace8bb59516ab5a2b569455ad06bd59cd76b31a756534da484b535495a5491ed6423aac64735888e2b091b560235aba4691648c5d389ed5a13aab22735584e2a989b552135aa2268c904c4fa81ed4c03aa960735280e2a281b544035a820685ec0c62fa2a4da254 13 8191 6 63 11 2047 23 8388607
def cc_8_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01c00c00b65b41b40b40b027da7827617607417027007006e135d3402e32e02a22432022001a31051000c2006000000 0x2832446666815fc8f2bf11857d03caf8060604132bc91e578230b0c8bd615176ba22ad65452b086ad5d0d56c19a756534da544b539095a5791ed82239b0246b19c8c5ce8a4b3c14175a27b6004e6bd89ab2c13140409a6b4114fd81ed7a039aee06a6100c4019ae4e22440066b91b0951bf1aa4dd2443580895d117ab322ed7535ead06bb5d4d3aba1a4d6b342ad26835cc9764b92cc85255ae44a34f8936949254e3246a0a48b370912b88aeb8d1596e62ab5c0545ce09cb3b131ade0ba724164d982ad6e05140207a6ac0d6b61ae557138a840695a8d72af11a4da2548e4491230910019aa55f2340066895604e2a181a482234ab82715544d2a801c54903426249443091aaf92e45e23cab6251550492a7814548024 12 4095 5 31 11 2047 23 8388607
def cc_8_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x662c45692b1560a4548280d00a014026113d2023846080600000000000 0x4da25491848941cd522f92e46f24d26249443091a83922cda4548e46984c4d28861a34e7254b14299624502c1a2f56745db0c6b5614d66ba9ab567351aea68d610d169f92ed2b25a9d44ad4189567312a48b24db26495648926c8924590246b1e48b6389124a120b7914db1a293630515c40a09b904db16093620114e1820d6c344ad46a93949122f11c48223464e270d544d0be01c195034 11 2047 5 31 11 2047 23 8388607
def cur_8 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_8_44 (Nat.sub p 1408)) (cc_8_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_8_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_8_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_8_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_8_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_8_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_8_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_8_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_8_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_8_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_8_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_8_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_8_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_8_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_8_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_8_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_8_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_8_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_8_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_8_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_8_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_8_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_8_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_8_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_8_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_8_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_8_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_8_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_8_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_8_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_8_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_8_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_8_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_8_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_8_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_8_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_8_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_8_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_8_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_8_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_8_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_8_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_8_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_8_0 p) (Nat.blt p 32)
def f_8 : Nat → Nat × Nat := unpackForestF 0xb1092ac4249b10922c4246b10916c4244b10526c4145b10126c494cb12502c4045002d3ebbc5eaef176bbb56aeed3abba39aee8d6bb939af88f2be230af80f2be030aee4d6bb839af08f2bc230aee0d400b4badcd3ab7349adc976b7251adc576b7151adc176b7051002d1eb635ca8315ab535ca83156a0b5ea82d76a0b4ea82d36a0a3aa828e6a0a38a828daa0a35abcd36af345a828d2ada38ab68d2a093aa824e6abb4aaaed1aa0938aa84a2aa124a824daa0935a824d2a6a38a9a8d2a6938a9a4d2a083aa820e6a0838a8c4a2a3124a8c0a2a3024a820daa0835a84d2aa1346a820d000b43a70d769c355a70d269c345a705269c145a701269c04500293e96b5ea5ad7696a56a5a93a96a46a5a8fa96929a5a49696829a5a09400a4ba1ed3e87b4ba1ed1e92938a4a4d292838a4a0d287b43a1e91a87a3fa1e8ee87a37a384a28e124a380a28e024a1e8ce8c828a320928792fa1e4ae87927a1e48e89928a264928782fa1e0ae87827a1e08c00a4a9fad7684938a124d284838a120d27eb51a0e9227eb4d9fad167ea4e9fa92680858a021527e95d9fa5467e85d9fa14400a47986d3e7ca369f249661b4e98693e61a4b9e4572791509e41727905098691e769289da492768289da09261a439d6d7261a3f9ced3a73b4d9ce4d661a3d9ca91261a3b9868de6ea4e9ba8fa6f9289be0926ea329ba53661a359ac9726b24c9ac4a26b1249ac0a26b0249868ce698489a61126194f99c4f26713499c0626701498652e6194798650e6184f98612e62a5c98a9426295c98a5426184798610c00a469829725935697e9725935596497a5925d96493a592469648fa5923d96e9165923c9644a6591259640a65902500290e4fb5e93ed6a4fb569544e2551349540e25503493ed4a4fa5a94c9325324493e95a4f9399440f25103093e4d64f83993e0d400a3f91cd6a4735691cd3a4734d91c97a4c35491c96a4b24891c95a4725291c91a4723e91c4a64712591c0a6470250028ee462448f517a3d45a90c5724315090c172430508f515a3d4528f496a40b50902d223d2568f48fa3d2398f45363d1418f41363d0410028de1a35a868d5a3b24c868d1a3a24c868d163924886897a1a25d8dc92a37246868972342548d04a2341248d00a23402486896a3324886895a1a2558c292a30a468c28da1a2548b49722d23c8b44a22d1248b40a22d02486894a1a24e8689361a23e8aa9521a23d8a4972292548684aa1a12989c92a272468684a22595c8965521a12686849623a4a88e91a1a124884972212548844a2211248680aa1a02987c92a1f2468680a21c95c8725521c8188720521a0268680961aa4a86a91a1a0240028cdfdb4a7f6d25fdb487f6d19fdb457f6d12163547f697614b48852d11fda5a84c8e2132347f695a123447f69560eb4e83ad360ea3a83a8da0ea3583a8d1fda54834d220d3447f6929fda4982e915fda488288e20a2347f6919fda457f691205b48816d120723481695205a48816911fd84a7f612603a4a80e919fd8488008e200234806492001548004e2001347f6119fd8457f8529fe1467f61100094f7d0d69f43567ecd11fb0447d0979f425d7d0559f414e7e0931f82407d0519f413e7d04d9f412e7d40f1f50347d0065f401500252de635d7c80e1f2034798d45e625d798945e624d7be911e624a798919e62457b08f5ed0347b0539ec142798911e92347aa491e91447a60d1e9034798539e6149798175e684c79a111e605100251de5134764d69e415c764d59e315c764959e215c764955e1254764579d915d764539d91467644f9d913d7644f1d91367644d5db94d76e515d91347644b9d912d764065d901500250dd7a4875e911cfb5e73ed69cfb567508e1d42347500e1d403473ed49cfa5a748931d224473e959cfa3973e8d5cf83973e0d40093f701169c0456700d69cd344700d59c025a72e911c0256700939c024d71e951c7a4871e911c784871e111c015e700569c6244700559c493c7124d1c0152700519c282870a091c013e7004d9c012e700065c00150024edbd3446f4921bd2446f4121bd04467d1799f45a6e8971ba2506e8171ba05067d159b8a386e28d19f4526de9319f25a6d4d41b62346d4d31b534467c9599f24e67c935b2a4a6ca9199f24c6c69519f2426c0971b025467c905ac24d6b0929ac2466b0915ac2446b2511ac12667c9019f15a6a8d41aa14467c5599f13e67c4e5a714c69e511a714067c1399f04d68e529a394668e129a403468e1199f04c686931a22446869019f04267c1059fa4a67e9199f0400024dd86c5a61b15986b5a672d1186b5666e53186a4666a53186a45660d21982546609219824461a5799681865a0518695a6569118695664a4f19293464a4b19281864a0518695261a5398694d61a4f98693661a4b98692d61a069868196309298c2466304e98c13661a0618681661a0558734a61cd198724a6228d18724661c4f58713561a050009335d4d69753565d49798335460c0a1830245d4969822485d49597fa4c5fe9117f8285fe091752525d49397d8285f60917524a5d49197aa5c5ea9517a8285ea091752425d40a9750295e0929782465d40a1750265d409575a4a5d6919750240024bd63b5a58ed5963b4e5c6d5171a345c60d163b4258e9297024058e91963a3e5ba0d163a3d5b69516395e5ac5316b1445ac0616b01458e5696a24458e559639525a25216394e58e529639465980616601458e5096393658e4b96381958e0540092b582d2160b445829116084858211154b5e552d6954b56552d4954b4e552d295c24c5701315c040552d195a82856a09154b4255296958a5056292154a56552529572405525195492e5524a55483d5520c4009274e4d69393564e4d3951b545460d1393425424f13923653e4f13923553a9213915e4e45754ca4a5329193915c52e5513915a52a921391564e455549024518929462465188f9470245188c9461254e45514495c5124f1391524e45394295c50a5513914a506911412404e45193e15c4f85513e12c4f80613e0144e45093913e4ee5513c0444ee0d13913d4e44b93912d4e40653901500248d32b494cad1532a5a4ca95932a4a4ca92532a484ca91932a454ca911329494ca5140084f4a8d692a3564a85792a15d4a81592e9384ba4d12a04e4b49312d2404a81192a03e4a80d92a02e4a80992a01e00212d1db5d476d451da5d4769451da4a4769191d95e494921252444765752194a486519231444864e9219364860d91d95c4765491d95147c9291f2464765411d84e476124008474720d10235a46e1710235646a17102156466171021554081790205d4081390204d45892916246408131020464081151324a44c919130464081110203e444131110444080f50203c4080d90e84c43a111020354080d10202e42c1310b04442c0f10b0344080b50924a424919090464080b102026418131060444180f10603440809504a4a412919020244080790284440a0b10201d00210ceb45a3ad158ffa483fe910eb35e3f84e0fe1343acd68eb3563ec8e0fb2343ec4e0fb1343acd48eb25a3e2d10f8a4c3e2910eb2563ac8e4eb2353ac534f60403ac514eb13a3ac4e4f1b4a3c6d18f1a4a3ca8d0f1a463c64d4eb1383ac4d8ef24c3be910ef2403ac4d4eb94a3ae518eb93e3b2510eb9323ae0f8eb1340020fcdeb5a37ad58de95a3a2570de95639e4d0de94e37a534e5a48396910de85e37a168de8563880f0e20343880b0e202437a148de84637a0f8de83637a0b8de82637a0780083b374920dd244321178c845a368970da250368570da150321158d7a3835e8d0d793835e4d0c8452320d68d6350320d58d524c320968d3b5034e910c8256320938c824d344928d1246320930c8242320904ce24a338918ce026320900c814d320504c813d3204d4c805a328d40ca05c320158c90243200f8c80390020dcb9b5a2e6d58c604c2e6518c504c2e6514c325430c920c32442e6178b985a306910b98562f8130be03c2f80d0be02c2f8090be01c2e6148b984e2e6134b983e2e60d8b982e2e6098b981e2e6074008332b8d68ae3562b8978b69282da490ae25a2d6920ae2562b8948ae24e2b8928ae2462c4970b12542c44a0b11242b8908ae1392be550ae1312b84a4ae1250020bc9db5a276d589db4e2acd50ab134276d089d94a2a69009d9462764f89d93d2761789d85a29a9109d856290130a40442900b0a4024276148a293828a4d09d84e2840b0a10242761289d8462761089d8362760b89d8262760780082b2729108d35e234d6899b5c266d409995c2665408d3562628f08d35225c4e097134234d388d34a2569308d346234d088d25a24c940932482349588d13d2344c48d1292425508d1212341288ea4023a8c08d0462340b88d02900209c7a35a1e8d587a34e22ad507a3422260f07a1362220f07a13521e9207a05e1e816885a542169207a05620a1308284420a0f08282c20a0907a0521e81387a04a2029007a0461f61707d8541f60b07d8241f60707a0421e80f87a03d1e80b87a0261e80787a01d00208c65b5a196d5865a5a1de91065a561d0d20743441d68d0742541d0920742441965786595a1ca910659561c44f0711341965486594e1b85706e1541b84f06e134196528659461965086593e1964e8659361a85706a1541964c86585a19615868134196138658421960e86613c1960d80081f1920d047b5a18e17047b56184d10622341849506114411e97847a5211e92847a4611e5285e13411e5184792e11e4b45ba4816e9104785e1680f05a03411e1684785615c1305704415c0f05703411e1484784e1540f05503411e12847846148170520541480f05203411e1084783e11e0f44fa4a13e9184783c11e0e84783611e0d449a4a1269184993a1264d84983a12a090498361260784783411e0c84782611e0780081b0ccd683335610ed2043b4410e92043a4410e1103325e0cc9684215c0cc9584093c1024d0332520fe4d03324e0cc9283d24c0f49003d04c0cc918332420ee0903323e0cc8e839b480e6d00332360cc8c83812c0cc56836a440da540331560d60b03304a0d2500330460cc0783301900205c0135a004d582eb440c28d02ea540ba5102f1440ba1100125e0049480124a0b2530012460045682b15c004558299340a60d00114e0045080113a0044d82702c0044982602c00449423a5408e92023a4408e1200105e0881302204400416820a44082540010560761301d8440760f01d8340760b0010520724e00104e00413419a4a0669181993a0664d80104c0621100104a05693017244056900158400560c0010460041140da4a0369180da3e04a9100da320361281104c036118100240360f80d8320360a80d826036058010440301300c01c0041080b0280040f80984c0261100103a0040d80685c01a1500684c01a110010320040b80102d0100f0040340040780193400a090018440060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1428 bds_8 (dagTraceF m_8 s_8 7 f_8) (cur_8 0) s_8 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_0 : treeBlockF 0 32 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_1 : treeBlockF 32 64 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_2 : treeBlockF 64 96 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_3 : treeBlockF 96 128 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_4 : treeBlockF 128 160 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_5 : treeBlockF 160 192 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_6 : treeBlockF 192 224 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_7 : treeBlockF 224 256 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_8 : treeBlockF 256 288 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_9 : treeBlockF 288 320 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_10 : treeBlockF 320 352 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_11 : treeBlockF 352 384 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_12 : treeBlockF 384 416 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_13 : treeBlockF 416 448 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_14 : treeBlockF 448 480 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_15 : treeBlockF 480 512 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_16 : treeBlockF 512 544 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_17 : treeBlockF 544 576 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_18 : treeBlockF 576 608 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_19 : treeBlockF 608 640 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_20 : treeBlockF 640 672 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_21 : treeBlockF 672 704 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_22 : treeBlockF 704 736 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_23 : treeBlockF 736 768 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_24 : treeBlockF 768 800 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_25 : treeBlockF 800 832 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_26 : treeBlockF 832 864 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_27 : treeBlockF 864 896 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_28 : treeBlockF 896 928 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_29 : treeBlockF 928 960 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_30 : treeBlockF 960 992 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_44 : treeBlockF 1408 1428 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) = true := by decide +kernel
theorem nj_8_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_8_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_8_1 h1 h2)
theorem nj_8_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_1 (fun _ h1 h2 => treeBlockF_at nb_8_2 h1 h2)
theorem nj_8_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_2 (fun _ h1 h2 => treeBlockF_at nb_8_3 h1 h2)
theorem nj_8_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_3 (fun _ h1 h2 => treeBlockF_at nb_8_4 h1 h2)
theorem nj_8_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_4 (fun _ h1 h2 => treeBlockF_at nb_8_5 h1 h2)
theorem nj_8_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_5 (fun _ h1 h2 => treeBlockF_at nb_8_6 h1 h2)
theorem nj_8_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_6 (fun _ h1 h2 => treeBlockF_at nb_8_7 h1 h2)
theorem nj_8_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_7 (fun _ h1 h2 => treeBlockF_at nb_8_8 h1 h2)
theorem nj_8_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_8 (fun _ h1 h2 => treeBlockF_at nb_8_9 h1 h2)
theorem nj_8_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_9 (fun _ h1 h2 => treeBlockF_at nb_8_10 h1 h2)
theorem nj_8_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_10 (fun _ h1 h2 => treeBlockF_at nb_8_11 h1 h2)
theorem nj_8_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_11 (fun _ h1 h2 => treeBlockF_at nb_8_12 h1 h2)
theorem nj_8_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_12 (fun _ h1 h2 => treeBlockF_at nb_8_13 h1 h2)
theorem nj_8_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_13 (fun _ h1 h2 => treeBlockF_at nb_8_14 h1 h2)
theorem nj_8_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_14 (fun _ h1 h2 => treeBlockF_at nb_8_15 h1 h2)
theorem nj_8_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_15 (fun _ h1 h2 => treeBlockF_at nb_8_16 h1 h2)
theorem nj_8_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_16 (fun _ h1 h2 => treeBlockF_at nb_8_17 h1 h2)
theorem nj_8_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_17 (fun _ h1 h2 => treeBlockF_at nb_8_18 h1 h2)
theorem nj_8_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_18 (fun _ h1 h2 => treeBlockF_at nb_8_19 h1 h2)
theorem nj_8_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_19 (fun _ h1 h2 => treeBlockF_at nb_8_20 h1 h2)
theorem nj_8_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_20 (fun _ h1 h2 => treeBlockF_at nb_8_21 h1 h2)
theorem nj_8_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_21 (fun _ h1 h2 => treeBlockF_at nb_8_22 h1 h2)
theorem nj_8_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_22 (fun _ h1 h2 => treeBlockF_at nb_8_23 h1 h2)
theorem nj_8_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_23 (fun _ h1 h2 => treeBlockF_at nb_8_24 h1 h2)
theorem nj_8_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_24 (fun _ h1 h2 => treeBlockF_at nb_8_25 h1 h2)
theorem nj_8_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_25 (fun _ h1 h2 => treeBlockF_at nb_8_26 h1 h2)
theorem nj_8_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_26 (fun _ h1 h2 => treeBlockF_at nb_8_27 h1 h2)
theorem nj_8_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_27 (fun _ h1 h2 => treeBlockF_at nb_8_28 h1 h2)
theorem nj_8_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_28 (fun _ h1 h2 => treeBlockF_at nb_8_29 h1 h2)
theorem nj_8_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_29 (fun _ h1 h2 => treeBlockF_at nb_8_30 h1 h2)
theorem nj_8_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_30 (fun _ h1 h2 => treeBlockF_at nb_8_31 h1 h2)
theorem nj_8_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_31 (fun _ h1 h2 => treeBlockF_at nb_8_32 h1 h2)
theorem nj_8_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_32 (fun _ h1 h2 => treeBlockF_at nb_8_33 h1 h2)
theorem nj_8_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_33 (fun _ h1 h2 => treeBlockF_at nb_8_34 h1 h2)
theorem nj_8_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_34 (fun _ h1 h2 => treeBlockF_at nb_8_35 h1 h2)
theorem nj_8_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_35 (fun _ h1 h2 => treeBlockF_at nb_8_36 h1 h2)
theorem nj_8_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_36 (fun _ h1 h2 => treeBlockF_at nb_8_37 h1 h2)
theorem nj_8_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_37 (fun _ h1 h2 => treeBlockF_at nb_8_38 h1 h2)
theorem nj_8_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_38 (fun _ h1 h2 => treeBlockF_at nb_8_39 h1 h2)
theorem nj_8_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_39 (fun _ h1 h2 => treeBlockF_at nb_8_40 h1 h2)
theorem nj_8_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_40 (fun _ h1 h2 => treeBlockF_at nb_8_41 h1 h2)
theorem nj_8_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_41 (fun _ h1 h2 => treeBlockF_at nb_8_42 h1 h2)
theorem nj_8_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_42 (fun _ h1 h2 => treeBlockF_at nb_8_43 h1 h2)
theorem nj_8_44 : ∀ i, 0 ≤ i → i < 1428 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := block_join nj_8_43 (fun _ h1 h2 => treeBlockF_at nb_8_44 h1 h2)
theorem nc_8 : ∀ i, 0 ≤ i → i < 1428 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1428 (dagTraceF m_8 s_8 7 f_8) cur_8) i = true := nj_8_44
theorem lb_8 : LowerBin m_8 s_8 g_8 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xcccccccc33333333
def s_9 : List Nat := [0x4444444411111111, 0x33333333, 0xc0c0c0c03030303, 0xcc00cc00330033, 0xcccc00003333]
def g_9 : Nat := 0xc040c13131333
def ep_9 : Nat := 0x40000000020000c000800000020000c040c0202020000000000000000000000040010101000
theorem epk_9 : ep_9 = edgePack 0xcccccccc33333333 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xcccccccc33333333 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cc_9_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540aa0520e901480a4052029013459a04c066012c19604b025812c096047123811818c04602205100860a9680d0001 0xe24c0369000d1400301700b85402c0f00a8340280b0091280200b00685c0181500584c0141100182400c0f0028340060501ba5e06a9481924e0629081823a05c8d80392d0044a8161260524941405e04e1681285603e1480f04e03a1280c8460261080883e01e0e8070360120c80402e00e0b40201e0040767334f9acd2e63347966d0e52a4f92c92e412478d690e2ba3f8888ee16a377d68cdf094f79e52de214775050dc813f6f64eda99376684cd8c92f5fa4ad6d92753a48d4804f4ec12d3184744210d0603f3e60ece00373100ccab82f25c0ac808271b008c5c81f0fe06c1c81700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_9_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03a0330e41bc68f910201400708e01c0304584a094024248080900200308600c0180284500a014028050005 0x1e03c7a491e1407c941d83c060b3f25efa96bda59f4963c256ea94b9a51dc9435a4ed492b2246c690afa3ebc8eaca36b08caa95aa255a714a9051a293e804c9d12e084b5f82e100b5f81e74065601252045c0446c8d1302468d7198343409090245e0f1682c56941502c4c541204c46111103c420d1002c 11 2047 5 31 10 1023 18 262143
def cc_9_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9c8c8c8c8aca8a8a89a98989182808072696861595843404032292821200b01 0x8c492eb58b8d42db48b4d02ba50ac4b29924a85429140a0942792c965026124969026a409454249408e5423128864921940889421154824b0182c 8 255 3 7 10 1023 18 262143
def cc_9_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8862088211842107c9f078595641725c161581512e8b02c092240902409024090114310c0300c003 0x1f1173e09e7445cf22b94c512b92c52254ee279d84d2a0923e23ce8279c0493809a5024a9448d1c8fa21197213de226b5c4b77892be02956043b4d7361aa69458d08a19c93331206514c9224988973092a60124 10 1023 4 15 11 2047 19 524287
def cc_9_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208208207857807617607416a56626606416406406216206015e15e05e05e05c15c048a4424404214204013c23c001e 0x4f85c9e0a93a0f2701a248249824930512692e4ca548b2712e4d18092028343b049144924492479348e499145125126c9a459229d2050a349f461328b2551249a200e9d815050688c090181e0303c744b0f8942e12f5b252b449d6690ac91d58a36b025d5e4b4e89281122ae0bd5616aa82b52852a409d4212a80234d8429607d2a0f61c1e4303a8506d080d60c1a410328104c74096000f0101d 12 4095 5 31 10 1023 19 524287
def cc_9_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01d87b0760e06f69c1361606b8541a42404708d09622c0580b012220240080100200194300600c008800800 0x1026178572ecaa0912cd74b5ac95b552569a46d247da08cb3caf6715acd2ad9454b1ca76114ac128d8050afc9f5f13abd26d744ca00970392db00555e0a4fc13038213f02d02055e4224902c910596e8d2401e2b0248e0596ad71941a4682c8c0789e0922c1e20824600792e0b0b40a4403c2a0495a0f2b01a3c95ca9099501129c1e5303454049460f2881a3294c 11 2047 5 31 10 1023 19 524287
def cc_9_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb89686d05a0ac55054b261482885101e2382700c1161282500a0140204400800a3140280500a000a00000000 0x3812e6fa5412250c04900c1a0802c4604806053fda77eb42dd27bb24ebec9b7c935f80bdee16bd02b77052ed09dd812ba02370842de07dba0f770174102adb04c1208b680f6c81d202487057050926a240332985e49344aa08124202904c4b3309e65934c96b990d50509c6315cc52a9884f30c9a0d12c 11 2047 5 31 10 1023 19 524287
def cc_9_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa09290898881808080807270707070704d484848484833303030303030060000 0xfe269d60d3f01e7d03cf62b9ea543cc2679044f1079e00b3bc1275a40ea299d25039c2e73054e5079c80b38c127101c 8 255 3 7 10 1023 19 524287
def cc_9_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a8302e00c0180300546a81502a05409c738260cc098120a30c6088310210c20841005f0be07440f010001 0x1214589022847c9323c2991d1408d92e4689521e469191288c0924180922a4a114150898284448f21e4810e1400291a0144f2122a9062400189e00c0f2060592d35e961ad49cd5a486a52334e911a5470d1a2e6851625a8912b44092a1a48d0223e6d11ec304f57c2725913585898c284a6102430704a828234100f9bc07b0402e81014bec089f204300034 11 2047 5 31 11 2047 21 2097151
def cc_9_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0180300565ac158291520a4140680484901186304601f8380700e01c0380700640c01800180000000000000 0x9f85c9f054878349e82c9e02481834230249b0249ba3e9aa329a02d818250802cab34eaa342a994aa8946a813ea793d811356c932a705ea585aa5056a2852a204ea084aa00469d8429d036810359c82e9c02d9982c4302a990269882598024078229781e6c81d95b5c953509495c941508aa349312892924 11 2047 5 31 10 1023 20 1048575
def cc_9_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8403f0de84f40780bc01c085a228113048063c11e00e046822c21600b00580242120090048024012004141820c00600108002000 0xaf95caf1540913c03230ac92848940ad94aad146ac92e44922c3b5ac2b56c234ac1346c0a5ec025dbea5cbd25abca56bc255bba54ba252b9a4eb724ab6a46b424297a3e6ea3db3939b29312f92db112ab0929b0128ae926ae125ac1245d121a803aa7839820366e831820269d0258f8349b82c9b01caa934888349a82c71014a92407e0247d0349a02ca682ca6024a484ca40448a834a382ca302471038a182ca10248fa4c 13 8191 6 63 10 1023 20 1048575
def cc_9_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0d2d0d0bbb8a3a0a0a08b81808080805d58585858583529281a181803000000 0xbfa4abf2466fa54be128bd9247025cb1928af1247025cbb128ba92472a38b925cb8a5475a3cb8128b7924b625cb5a54b5128b492483024aca34b315403134b225cb1a5430124 8 255 3 7 10 1023 20 1048575
def cc_9_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8404201e0cf007413a01d00e807403a01a8ad406a03501a80d406a03015800c006002e08740302160880c3821c00a10308006000 0xcf05cce8547283cca82cc7024c501cc503acd836cc05ccb854cb03cca83424824c885cc8054c783cc70340a02cc503401814d294dc494adf146de145dd85edd05ddc85cd985ad9056d8855d7854d4052d384ed284dd203ed083dd003c9d83acf836ce035cd03470832cc82eca02dc982c4d82ac9026c6825c602409822c581ec481d78a34ad93448924bf24cc3150ad12472a348024cc1940bf25478a486fa54b2128af924 13 8191 6 63 10 1023 20 1048575
def cc_9_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x85421f4f86ab41a0d068341a0ad541f8f06a341a0d068341a07c381c0a85028140140000 0x6fd333649b054dea66e15346799e34cc166449370a9b73cdb1a6d4b36849ae5cd326688f33a69972cc812698f7606bae5cd6a66b0f35669aa2cd492699500689a35cd12a43cd32c598f24 9 511 3 7 7 127 17 131071
def cc_9_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1fc0f81f80f80e45e40e40e40e40d05c82c80c02c00c00c00c00ac5ac0ac0ac0ac0ac0ac0985980980941901024000 0xefa28774d43b68b1da450759267385338e281d6458eaa2847c9339a299c6140a901c418092a4055d2026e822c73d14034499ce14ce68a0725163908a1c724ce3120194530064980304cf722f7b516bd68b3ea458f2a2b79114bc48a3e0450ef1ad770d5b8269d8b34dec927760937ae4996e2498e122f5090ba6483d1240e60a772c53794298c2149320a2f1450b88283c3140e102769c1378407dc1039df0196f00c6a205505026 12 4095 6 63 11 2047 21 2097151
def cc_9_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b0760d8bb03606c0d81a0ae3316600c01803004ca981301c5380700e01c0380494710e008a10001000 0x1fe25c7f4951fc1287ec490e20287dc961f62506b8171b80543940f10f0340500b04902482c53a0a14d7045158914254c4e90713682417a0805a81415a000527fc119c10457e80f94103a7e40d8ec0327e00b8a102a7d40981d0227d00798901d7b1171f22487c4911f01487bc511ec35c76c971d6250740571c915078d171e925c7a0941e715c798541df458774d11e335c768971d525073c571c815077cd35e1345 11 2047 5 31 11 2047 22 4194303
def cc_9_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0180300600acb582b0522a4148290520a4138a704e09c1288fb1c1342680d01a0340588b01602c058062806 0x6b4d221e2488749121c14886c512191388604d21314c8485020f24c8389022045a87d15a1a35e85cd6a16356854d49f434e694d352323d8508e6112355a08c46b13d8404e60d1353004c60b04a828125c2046694105c20367fc0d5bf0346f41120715c818541dd0448100f2030348080b20102478d161ec45047c930eb2401945301a140 11 2047 5 31 11 2047 22 4194303
def cc_9_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0450200b0007c13e01f00f80722b901c80e407203901c80d056803209900c80640320168ab40580ac01408a004e08198002000 0x23e04c8f4111150348c40b22a0245fc9363b2458e0132370443c40f23002c8a40923304c8c81123103c8c00d0540241f0942251588b01322b0448a80f2290340800b04314089c936262458945246f14100c0526045997d1465e35d970d565b2599649465215d88856a571569505565305e9481765104e9401364f04c80012a4d046930116400446a010a3f03e8f00f63a03c5140ea390368d80d6350343b80ca3402e8bc0b62e02c2940aa2d0268a00962402407c08a2301e888075ad344 13 8191 6 63 11 2047 22 4194303
def cc_9_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xbced2a5272986338c2218461078de0709c05d5705c143398e0344d0340c1300c02c4b02c0a10a002 0x3801524904489c0924804410c0925d25091c1123b03c898092460548940d245044968912440541f00925805c908112562509541724104400c152430447741123e03c8e00d23302c8b0091ec450928d624e35090c171ad04c8f40f2370348c80b22b02492c4e2481409144d242140928d25e1341924936472459185264414190c136410458ecd50e025c 10 1023 4 15 11 2047 22 4194303
def cc_9_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa65a60a60a03a00a009e19265fa5e05c15c05825425405405215205204e24e04e04e04644414404020da0a10a0043002 0x78d1628224ca049028014c9fc500df2549f44a27c1241d0961ad04c774110f103c4540d02002c1500928e459a351468c35da28d5689259a1c9468615ea145766415588854a840569901568304e82012a7e0466cc10a7b03e52c0ea7a0363dc0ca7902e2ac0aa7802609c08a7701e888075b83549cd172691506e114268140098d726545c1e45726934d9a0d16650499581040335c9949400305c99117a2345d9d4d7617359794d56743519c8d36713459c09757a25949c9566f2519b857a6d15d9b0570ce1591e05566b1529a85466715099817a5305d99813a6404995c10a5404192c1126224892815261044938151ec044 12 4095 5 31 11 2047 22 4194303
def cc_9_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x94028893829814c026011868c0460230118084242021005ac2c012108044002000c1050428010106082040040000000000000000 0xb68d3ad8342b5897ad4252b4493ad0242a8c8f6a023ab388dacc235b2c57aca15db24572c715ab1055ac3155adc552b3152ac853aaf14aab051aa6142a944faa313da884baa012d5940f5080353400b4400252e80769f019a78054090116b91526145c6b8d729a138a644d29515ca505427745e9491769c35da6cd55ee34da60d2697345854d052d24da58926932455d09047e14da48526911453285068605aa141666605694814666046a101168f24878c11273044a2c940df05c1d009288244960112550541e457026150 13 8191 6 63 11 2047 22 4194303
def cc_9_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8821184201802008012e48120480f33c0f03c0d2340d02c8b02c0b02c0b019460180421004008802 0x2be2495e24cb091f5808cabf29d5e942aec9f5744caa425b5092aae4935704956605a848253440e884056b62b95a93cad096562572b02a957240ab4a0556572aa2a95492caa00c54e052a42a801934a84aa006490060780802c 10 1023 4 15 10 1023 21 2097151
def cc_9_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03d87b03fc782e85a1b40604b8541a614c080ce11c0304600a1140242480901012003844182304008000800 0x193c1809a5f4d7af96b57bb56bd9a95e6d3af269577b46bb9a15da96aeb4ad6f23ea891edd256ae62ad7214ab80a35be4faa527b6f92eb7894d9c48acc2436e83d2181c8b20d6dc062588190b808d84552c108960154ab89a5b20d2bf2a96b944af8a25aa8d2c52a963124af0a25a6d72bb2a969134ae8aa55a492b92a96793cae0aa59a4f2c82a964154af89258c542bf29962940ad8ae5484f2a125960824 11 2047 5 31 10 1023 21 2097151
def cc_9_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc86a7940280484901202213c4780f01a2340680d0162282500a0102200384700e01442804088010018411001 0x180158bfca80244831869d8ab42c512d62695b1249588246c3d1f61c8f6de46b50232c34af61856b0b2ad85152c1ca760c52b0528d82142c0c9b5bc4d70225d5012d59c1ea140d4b2052180212f80ee02066fe02a07811bf1a45f6d12f82b976234ba0925ead72f46a978a4cbc0a65c6492ec4a173944ba89e5d0942e72897293cb88a25c6902e12800193c 11 2047 5 31 10 1023 21 2097151
def cc_9_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4198b20e21c40af140a8050090910a013c2780d11812c250490920202400800a31021843006004400400000 0x18f35cbc09a5ca4904604999b5acc5ab66097b2d4b596256cad2965493b2949594246c8d216048faa347b9095ec7ca963a53b1c2858793ac389cdbe4daa32636f926c0c928be0b71b0538d025208109a40744502b78934c5d1a62c0d2b42496b95caa492622902d229967924b349a568522c625976134c25ae610d52a92715692cbc52656c572c82a802834 11 2047 5 31 10 1023 21 2097151
def cc_9_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc590720621c4180700600c0168d3d241480808f09e03c0688c09612c0504909202404809008510010820002 0x1a035ccfdaa006512ad26001924cdcac66c5401a241a925ad412b67a93739495a6a46d2d22e388fad0465a495ed1cad68c55b412a59f14ecf4a6e784fb042759d936a98996744bb3925a598290c410980077380339a81504c08d6a8d3322a19114cad52465e0a32e0497c15cba09255c8f2f029993a5cc992a5c64932505192024c892a5f05132026975124 11 2047 5 31 10 1023 21 2097151
def cc_9_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0711e01c01786e0d63a835029097e28250090920240388700c1180284500811002004008010001000000 0x35e130d809035f14cd7449359130d684d35924cd6c9700324cd605000314c1240937745edd916b71456dc114b5634ece8d376f24edb89376d24cca4926ef245db090b69241d909036115ed7054b5714ecf85375713ed584e74d132d2c4c71012ab8049b5504d28412464045d50104d301d1200574a124d445734f240d385334c14cd285234812cd144f344134d0c06342014 11 2047 5 31 11 2047 22 4194303
def cc_9_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41d0fa041a801002003a3702e01c0380700c11802e15c0b81512a0502794f01c1380684350600c008800800 0x1bf83cdf81a0280b38f4bdc6a52e2d277149375648b9ca42c491d5c88db892bdc415ae1cab70854b8328dab145e089f60c4eb8126d57932e00976724b4d505a270253080eefa0677c02a0e811de9246f291378289b1934dd52e6e8943730b9b9050ab9265e29335829971124dad2e6d49531127170934b8c926cc49366289b424dd9d22ec453b60285ac13ed3c996224ab6524c6a01d1340aec6d2362261af124 11 2047 5 31 10 1023 21 2097151
def cc_9_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05a0330e60c8390310e20bc5782e0d82b01584df181300508a01021c2380700c11803003182200200000000 0x33f6a9b1934d01ae680d72f0299cbb5cd7c9a72a4d3784b9ca24c1949e74ad7ba46bbcfb5ce79ad73ad5b9c6abcdb54e69a9700d3b3d69b79a3de651cf308d723463cb15ae4cab71652b8a293ab946cf4a0eae4db8326b8e92eb44910d60f792073c883526c1896806432023a8944e389a6904938c6b9a7134d30a269054386279c2934d28965e2932ae48154928 11 2047 5 31 10 1023 21 2097151
def cc_9_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa815402905402a0050027833c0981c90e48124092049024812017473a01d00e027003608a445002608e146043001608b0050200a 0xefc573b013400c553b2134d00d7348138bb04d2c6130c804b2d5120ec8572b513ceb04b2be144ed0d37b3345ec8537ac14aec451bb0145e384eb5d136c804bbaf122a201265a0412dc06436011eb04d0031241f054026120f0d177c2455ef0977ab25af0095bbe255e3492b5c246c7c8fad4232ef457bbc15deec53b8414aee851b41142ee44fbb813dedc4f30a13aed84dbb5135eb84d2b3132eb44bbab12da1c166590512d80a435021328077aa019ea40541f011e54513a7248e9891397158e5055378144cfcd535b134e844d3a1134e8c92ba2246e5c52ba0146e304eb5b136c784bad31222d406434011 13 8191 6 63 11 2047 22 4194303
def cc_9_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81a61a41a40a21a20a209c39a19a09629609609038e153e5015005004c24c04824614414404210bc062041040002000 0x33f15cf04513bf154cfcd53d924cf609034a140ad04a2b513cbb04d3d303cf480d02002c1d0563df45df79157dd25ef70977c7255eac94b9624ed4890b1423aba48dbdb156f1c557da14ee2052bd7146d1c50bd613ec304ebd5136b1c4cbd412eeac4b68905996c144d702d154094ce01df44067d001509c04778144b20952e8124b21142e712400cd700315c150093c745eeb5177ce35de78d6771355f34d47cc25dcb4966f7255f2c947ca24df24917c815eef4577c814ef1c527c0142ef85079313ed404cb1312ab9849bc605d2ac16478055f14144d601d14405740154ed04d3b3134f04573b1124 12 4095 5 31 11 2047 22 4194303
def cc_9_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc406203101745ba05d02e81740ba05d02b8d503a8054029834c0a605206510926460a3011028804011f04f027803a08170080001 0x1ff92e3fe2547fa250ff0490830123f815c7ee2a8fbc4f0710963f60187ea0283ac8c0aa81c0fe0307e2080fb80c1f91253f02467de474fb48d8aa8949d212162c052b64086161ad42a35681c69b030d2a139a34253458464bd0889760f92e41925a8304ad05c9560b12a41025281e49d0389360691f40c23d62a272b604c591896c0912a81025301c4a202093403125800248a98484aa01c8fd0312d005afec0a9fd014bf90287e804cfcc095f60120e10216c6268ad9151f38a832212c56c4b8be05703c8a63d445e7788baddcd35f51a4be9345734682fa0975f312aafa24d7ca492f9091595920bdd15a7b82b2f20559de0a8bc81467b628ae3c4e9b089b32112e5ac2441f8135f1824be204514a0822e00641b808be0254 13 8191 6 63 11 2047 23 8388607
def cc_9_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c46231188c3d5e0cd6432190c8643214aa04ca61148844194c060301807a2a140840800 0x20f25483a4a20e1248360a20d02482a9720512880a491ff0287ee0920aa5c8284a2099248240a20882400691001a347de09205a5c814951719247fa0a1fb02480c572029545524b1fe0187ea0515723062e4e1af14080492a00a4662e4a5b2921 9 511 3 7 10 1023 22 4194303
def cc_9_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008008007847807427217017007006c26c06c06446406212fa2832421c41c01a11431401211200e2045040040002 0x87c2b90f45421e02e43b0500064990c4500019262ad34c862498bc05321891f42823230605a4380948781a44045e87e8b50e915a1ca2943734e81a69b0e093a07926c3823e86e47309c8ca12918c3614e86a29b0d0531830a4aef1458662850c8506180a042f04d2820924701161702098202d21a04b0908d2010923f20246bc248fc40921012642b150802248fc0091f701242924c850280fb409213126420254848491078952058944061247fe050fe009210925420246 12 4095 5 31 11 2047 23 8388607
def cc_9_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9419409409409409408a557a5415215205205205204e24e04e0483442386380380380380323320076060060060003000 0x178a3c8b8d622db5023e8f22d13c8b24c23435e8cad6a323568c6d4a25b4e81cd363125a8c095a2b24a8aa9261c24681c9061c2368988d57993d8be4e62f1356084c58c1295b44849183d8ba0e62c0352760c4ab0291fe08614a3484c9122915c8a25421223c89e4a2271245e05315694082a9720f2545524a1719241c40a0830241ca0f22402c88e0922b34e8aad361bb45818d0a2a25e8a696a2825689a94a2624686e91625a3e8188f59492d8944a62492555e484c203d2200d4b702d88c0a6228251d808621a4488452220944 12 4095 5 31 10 1023 22 4194303
def cc_9_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xac558291520a41482714c198130231c608c1182304607c8f81f00f81c0380418801001082004008010001000 0x23fa5c8de49001a548e449001a348e2491741248e45723893c5684b23924d8e292a382468de9163e35d8f0d6a403568fcd563ea5e8f89763da4e89a92a3d24682090a3ca3e8f08f59592d8ee4aa3b1298ea4a23a1268e649637124566484ba02d8da0a6360251dc08621a448d4522349448ce4e23313488697230950 11 2047 5 31 10 1023 22 4194303
def cc_9_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01e60b283940ca0650310788090d4706285140880c10e080f837a0bc05d82ec07603a05b08d416a029314029820520200004000 0x1090902500a649f140568250ba04915a89e0f103c934059264092521af4a335d91a6ab1e0d4a311a742c3429444ad2349565092745324a93c48d06490a4e91f47823d66627abb44d596896c9c12993624ab1c484c381e9160352f405b2600a64b8128f70218864892411520f1aa2bc34092649121c542490a241e450920681218500019ae00325c58c8b8be0571f392e33223c5902a8bb04d15e0a248734d90c68b1848fa159193e714d57a28acc84b5d7892a8b0494ba0826180b48a0128df4542262684540d246a2f47945d92a6bb194d661d1aac9435192269b23cd164712f47d25d91c49d2349264012147e2418c047d0a88ca460af48b15d9142b8c305657b8aac891529102a3214541f30a6bc914566225abac4964202e94b05924e0ab20c14545024a5c04130a05a4480964092e470124 13 8191 6 63 11 2047 23 8388607
def cc_9_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x8418408408408028008008008008007a34f64e04a24a04a04a04434404214204204204203c309a061041002000000000 0xcd125e09e4bb1303d86a12d84f25a8984c045d97c8b531115a6122acc135e9806bb2fcd3a5f1a6c6323d97a4732e88d608118b9a13d9722732e04d5a0898a8d0594be0a28540f65b81ccb4035350063055152590a241535c95e2712b84d15b0ae0e045095029929c5024ea2f47c45d9626bb2c0d56201a6cad34995868b18cd065212d4a325991c4ad1f0946471234a22457d02baf285557d0a6cab14995428ac285054602ca5e05125a09b2a4126530229450419024891fc9517c0ae2c6150 12 4095 5 31 11 2047 23 8388607
def cc_9_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0aa0a24a01a00a009e19c165c6216205e25e05e05e05835615605605605605605604a613c1201011000e1064041002 0x4dd34d9a868aa3c12531020b4823c35a09878cd6272a2f4e445d9a68ab2f914a719ab4d33559c469d2f8d363291ece12399c046b0648c5cf09ecdf13a9bc2733704e26d89b4da1359b2268d1c4c54702ca6005144009a7781150b81ecd80399ae06a6cc0c4019ae00335c9a8271078952688944d012467e8a86e0150ee8224cb03c9940693240b2640124d345e97e8bb354d7a609aecd534e9a6693310d0a611a0cd225d8a64b30e895667928cb024d91e48b338575c40acb7115599a2a2f78525e10a0ccc05d4100b279415663828a9b04d4e208a87c0f4ee01acc535c9866b90909222192234a1486f028800cd51a409c363134 12 4095 5 31 11 2047 23 8388607
def cc_9_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3e42dc2d03d00d00d00d00c43c40c40c40c40b83b02a049c19c0162101082080080080080002 0x2219224f21489da28924cd520a92e42124d92648b090d327889c4ec1349e44913c4911bc0a234a34c9da2713b04d1a02283e01587c0692e80d06590a6c9214535c0b938917a6022ece535a9c86b3354d5a601a8cd53469c668b2c49764892ac4024d9f04953dc9267b1244f52469e848b3cc91226920bdf1597862a2ddc536780a54ef1499dc2913ac51a750a2ce9144708282a701753902a9ee04d9d009339c11500020cc53449866a93744e26a1aa363134 12 4095 6 63 11 2047 23 8388607
def cur_9 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_9_39 (Nat.sub p 1248)) (cc_9_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_9_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_9_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_9_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_9_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_9_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_9_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_9_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_9_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_9_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_9_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_9_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_9_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_9_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_9_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_9_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_9_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_9_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_9_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_9_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_9_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_9_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_9_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_9_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_9_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_9_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_9_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_9_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_9_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_9_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_9_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_9_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_9_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_9_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_9_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_9_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_9_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_9_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_9_0 p) (Nat.blt p 32)
def f_9 : Nat → Nat × Nat := unpackForestF 0x273a4a9ce92673a489ce91a73a459ce91278a489e29127394a9ce526739489d84e2761349ce51a739459ce512738499ce11400b4f9af17a6bc5d9aed5a6bb4e9ae8e66ba359ae4ea6b9399bad366b9389ae4da6b9359ae4d26b8399ae0d400b4b98ed3a6a13898ed2663a5d9a04a26812498e9466395d98e5466385d9900f2640349900b26402498e14400b4798ad725a456986d725a455968d7a5a35d968d3a5a34d9688e65d93c9764c25a2359684e65a1359680e65a93c96a4c25a035002d0e5914494cd765335595c4e25713494cd265334594c5265314594c1265394c94e5025304500293e4bb5e92ed764ba5692e93a4f94c93e5024ba4692e8fa4b92992e4964c82c9320924b82992e09400a4b906d7641b5192492249144906d3648340906d1641a4e9069264195e9065764195c90654a4195190cd36433459065424185d90614400a47902972363568fe972363558d897a3625d8d893a362468d88fa3623d8d84aa361298d84a2361268d849637a4d8de92a37a468de916361248d80a63602500290e349488d25122c35e8cc4e2331348b0d6a2c3568b0d4a2c25a8c25422c2568b04e62c1358b00e62cb588b2d422c93c8b24c22c0350028fe22b4e88ad3622a5e88a96a2895c8a254222a5689c4a22712488a94a22a4688a8fa2292988a4962382c88e0922282988a09400a3b882912209488825121745e85d16a1d95c8765421d85c8761421745685d14a1723e85c8e61714e85c5361714c85c50a171418628fa1714085c136170410028ddf635a856541f6356850932141407d8d1a1324c7d8d16122487d8979f625d84092a102467d89720d2548344a20d1248340a20d0247d8969f62567d8955f62548229720892882249208828822091f62527d8939f624d7d88f9f623d814972052547d84a9f61297d84a20295c80a551f61267d849600a4a802919f61247f8971fe2547f84a1fe1247d80a9f60297d80a1fa95c7ea551fa8187ea051f60267d8095f6a4a7e2101f6a467da8e9f70307da8d9f60240028cdf13497c4d15f125d7ce541f12557c4925f12457c4125f104500253df02547a1175e84557a0979e825d7a0559e814e7b0931ec2407a0519e813e7a04d9e812e7a40f1e90347a0065e801500252de2b5d78ad45e2a5d78a945e2a4d78a915e294e78a525e285d78a14400947753175d4c55782571d4a5677e571d4a55752579d495d752539d49467524f9d493d7524f1d49367524d5d7b4d75ed15d794d75e519d794575e489d49347524b9d61347524b5d48197520540094374c921d3244722d79c8b5d740929d02467424d1d0146722d71c8b5a722d59c8b55722d51c8b527228e5c8a3572ed71c895a72a4d1ca24c722559c88397220d40093f6f8979c71346f8949c635c6f8939be24d6f8579be15a6f8559c293c70a4d1be1526f8519be13e6f84d9be12e6fc0f1bf0346f8065be0150024edbc2486f0911bc1446a9179aa45a6e4971b92506e4171b90506a9159aa4526a8939aa24d6a8931aa2426d4971b52546a8905b2a4d6ca915b31446ca499aa2406c4d21b11306a8579aea406ba531af1306ba491aa1526b0971ad1346b2931ac1406a84f9aa1396a8135aa0410024dd9aa5a6a25719aa5669c901a714c66a919a614c66a915a514866a579a412c66a5699a9566844f1a1134684061a101466a5499fb5c67ed519a94e66a5359a93e66a4d99a92e66a4b59a81966c5619b15066a05400933634d6999150634d598d25e65c0a1970246349698d2566349498d24e6349298d246648971922546480a19202463490991254634579901346345498f35c6345398d1426340a58d0250024bd7f34e62c8d18b0345fcd097f25a5fc9597f24a6229017f2465fc8f97f23d5fc5797f15a5fc5597f152610d71843545fc5397f14a5fc5197f1425fc4d97f12e5fc0657f9585fe5417f0150024ad7db485f6d116e35e5b8d697c15c5b8d596e3525e8d717a3545b8d396e34a5e09317814c5b8d196e3425b8969762505b89597513c5b856973a505ce5116e1565ca4f16e14a5c2901711445c25016e1465b84b96e1295b80f56e03100249d4f34e5b20d14f3425ae5114f25e5aa8d14f2525a4d716913453c9394f24259e4f14f23659a4f14f23553c5794f15d53c5716415453c5696295058a5014f15653c5555c23e5820915c2325705395f1245705095e24c5704f95c1325704995c12553c5515a15c5684f15a12c53c5494f14e5605715815453c52956a4055a5014f14654e5715395454e4b15381854e0514f14253c4f95215453c4f54f12e5425514f12d53c0654f01500248d48b5d522d554c9385324d148b49522d1548a495285714a150522915489495225140084f51e9213bc594ef1453bb5d5169413bb554ee965442444ee9453b95e4ee5753b8564ee1393fa4c4fe9013f94c4fe5013b8464f84a13e1244ee0f93b8364ee0b93b8264ee0780084b4c8d75323514e71713234d4c8d153225d4c89453215e4c85753215c4c8549321514d0d35343454c85413204e4ca9413204900211d30a484c2111114594451451135d4ba941113554449652d2444449452c05c4445592aa504aa171111554441791105d4441391104d44413127350444119110454964e120b49482935241404829152094948a4d12094148213521140482115110444440f91e84c47a1111103d4769151103c4440d91b84c46e111110354440d11102e460131180444600f1180344440b51102c4440991484c4521111483c4520d11102544a93512a4544a525110244440791101d00210d06c5a41b1590da484369110d94843651106b5e4304e10c13441ad6906b5641ad4906a394245310914041a8d50693941c9310724041a4d40083f3e8538fa14d3e8178fa05a40c571031503e81590083c4020d10082c402090fa0523e8118fda5c3f6950fd9283f6490fa03e3e80d8fa02e3ec960fb2503e8098fa01e0020ecf7a483de910f79483de510e0c5e383168f635c383164e0c583cc970f32503cc570f3150383158e0c523c6d70e0c513c2d14e0c503bf140e0b5a3bad40e0b563b5160ed450382938e0a4d382930eac583ab140e0a42382904e9026382900e6c5839b140e694c39a500e094e382534e094c38d160e345038c930e3240382508e0941382500e083e3820e40083737e130c494637a130c4945312178c485d312170da0543680f0da0343680b0da024312168c4856312154d8035312150d485c352130d483c3520d0d482c352090c4852312138d3054312134c483e344170d10543120f4c483c3120d8ce85c33a150c48353360d8c48343120b8ca85c32a150ca83c32a0d0c482d3120b0c482631c170c705431c0f0c7034312094c4824312078c5034312074008332b0d68c31502b0d58ac34a306500ac3462b0978ac25d2fc928bf2462b0970bd9282f6490ac25a2b0958ac2552b0950ba9282ea490ac2522b0938b7a5c2de950b79282de490ac24a2b0918b4a5c2d2950b49282d2490ac2422b04e4b31542b04c4b1a5c2c6950ac12a2b04a4ac1282bc570af1542b0498ac1252b2528ac9462b24b8ac1240020bc97b4e2aa4d097b4225e528a924025e5189793e25e4f49785e2980b0a602425e1689785628c130a304428c0b0a302425e1489784e2840b0a102425e128978462781709e0542780b09e02425e1089783625e0b89782d2688f89b0242688c89a02d25e0b09782625e0949782425e0780082b204d788135a250d709435025057094150204d589292824a49081352204d388134a23b1608ec5023a9308e94c23a500813462309708c2542304a08c124204d088125a22694089950226140812562228f08124a21c900871402049188113d2044c48112921255081121204128832402041188102e2060b08102900209c800341b2d387f1341b2d087e03c1b24d87d03c1b24d46c85e1b21687a95c1ea5406c8561de130778441de0f07782c1de0906c8521b21386c84a1d29007494c1d25006c8461c4170710541c40f07102c1c40907101c1b21086fa5c1be9506c83e1b20f46c82e1b20986c81e1b2074008231749685d2561749286a2401749185d23e1a25505d2321745785d15a1745586593c1964d05d152190d70643541745386195c1865506193c1864d05d14a1745185d1421744f85d13a1744d85d95c1765505d13200207c4025e16e8d04025216ad704024e1009084023a1008d84012e1004b44005e1580f0560341001684005614c1305304414c0f0530341001484004e1440f051034100128400461381704e0541380f04e0341001084ba5c12e9504c14412e4d04003e1000f44424d1109144414e1224904414211e4d04724c1104f8441321104a8451441104984401d1000f04003a1000d8400351000d0400321000984001e00206c1d25e0749683e13c0749641d2580f25701d2560ec4f03b1340749483a13c0749443793d0de4d4381340de4941d2500d8d70363540749381d24a0cb16032c500ca93032a400ca5301d2460749083025c0c0950301240748f81d23a0b4d602d3500b4d202d3400748d81d2320ac9402b12c074568291500a64902914007455827a5009e4b01d14a09290026124096900249500925001d14608c540231280744f820a50086500209540824b01d1320740781da5007a4901e1400760f01d01900205c1c0440049781b23400494819b5c0660d00124e0049080123a05e0f00123605a0b0011260549401502c0044940105e004168131500041581004c0401101003c0400d01002c0041480104e0041280d24c0349000d1400041180a05c0281500a03c0280d00a02c004108091280040f80802c0040e80103601417005054014130050440040c80102e0040b40283c00a0d00101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1273 bds_9 (dagTraceF m_9 s_9 7 f_9) (cur_9 0) s_9 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_0 : treeBlockF 0 32 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_1 : treeBlockF 32 64 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_2 : treeBlockF 64 96 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_3 : treeBlockF 96 128 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_4 : treeBlockF 128 160 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_5 : treeBlockF 160 192 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_6 : treeBlockF 192 224 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_7 : treeBlockF 224 256 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_8 : treeBlockF 256 288 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_9 : treeBlockF 288 320 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_10 : treeBlockF 320 352 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_11 : treeBlockF 352 384 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_12 : treeBlockF 384 416 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_13 : treeBlockF 416 448 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_14 : treeBlockF 448 480 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_15 : treeBlockF 480 512 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_16 : treeBlockF 512 544 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_17 : treeBlockF 544 576 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_18 : treeBlockF 576 608 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_19 : treeBlockF 608 640 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_20 : treeBlockF 640 672 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_21 : treeBlockF 672 704 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_22 : treeBlockF 704 736 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_23 : treeBlockF 736 768 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_24 : treeBlockF 768 800 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_25 : treeBlockF 800 832 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_26 : treeBlockF 832 864 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_27 : treeBlockF 864 896 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_28 : treeBlockF 896 928 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_29 : treeBlockF 928 960 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_30 : treeBlockF 960 992 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) = true := by decide +kernel
theorem nj_9_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_9_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_9_1 h1 h2)
theorem nj_9_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_1 (fun _ h1 h2 => treeBlockF_at nb_9_2 h1 h2)
theorem nj_9_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_2 (fun _ h1 h2 => treeBlockF_at nb_9_3 h1 h2)
theorem nj_9_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_3 (fun _ h1 h2 => treeBlockF_at nb_9_4 h1 h2)
theorem nj_9_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_4 (fun _ h1 h2 => treeBlockF_at nb_9_5 h1 h2)
theorem nj_9_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_5 (fun _ h1 h2 => treeBlockF_at nb_9_6 h1 h2)
theorem nj_9_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_6 (fun _ h1 h2 => treeBlockF_at nb_9_7 h1 h2)
theorem nj_9_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_7 (fun _ h1 h2 => treeBlockF_at nb_9_8 h1 h2)
theorem nj_9_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_8 (fun _ h1 h2 => treeBlockF_at nb_9_9 h1 h2)
theorem nj_9_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_9 (fun _ h1 h2 => treeBlockF_at nb_9_10 h1 h2)
theorem nj_9_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_10 (fun _ h1 h2 => treeBlockF_at nb_9_11 h1 h2)
theorem nj_9_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_11 (fun _ h1 h2 => treeBlockF_at nb_9_12 h1 h2)
theorem nj_9_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_12 (fun _ h1 h2 => treeBlockF_at nb_9_13 h1 h2)
theorem nj_9_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_13 (fun _ h1 h2 => treeBlockF_at nb_9_14 h1 h2)
theorem nj_9_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_14 (fun _ h1 h2 => treeBlockF_at nb_9_15 h1 h2)
theorem nj_9_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_15 (fun _ h1 h2 => treeBlockF_at nb_9_16 h1 h2)
theorem nj_9_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_16 (fun _ h1 h2 => treeBlockF_at nb_9_17 h1 h2)
theorem nj_9_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_17 (fun _ h1 h2 => treeBlockF_at nb_9_18 h1 h2)
theorem nj_9_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_18 (fun _ h1 h2 => treeBlockF_at nb_9_19 h1 h2)
theorem nj_9_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_19 (fun _ h1 h2 => treeBlockF_at nb_9_20 h1 h2)
theorem nj_9_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_20 (fun _ h1 h2 => treeBlockF_at nb_9_21 h1 h2)
theorem nj_9_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_21 (fun _ h1 h2 => treeBlockF_at nb_9_22 h1 h2)
theorem nj_9_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_22 (fun _ h1 h2 => treeBlockF_at nb_9_23 h1 h2)
theorem nj_9_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_23 (fun _ h1 h2 => treeBlockF_at nb_9_24 h1 h2)
theorem nj_9_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_24 (fun _ h1 h2 => treeBlockF_at nb_9_25 h1 h2)
theorem nj_9_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_25 (fun _ h1 h2 => treeBlockF_at nb_9_26 h1 h2)
theorem nj_9_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_26 (fun _ h1 h2 => treeBlockF_at nb_9_27 h1 h2)
theorem nj_9_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_27 (fun _ h1 h2 => treeBlockF_at nb_9_28 h1 h2)
theorem nj_9_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_28 (fun _ h1 h2 => treeBlockF_at nb_9_29 h1 h2)
theorem nj_9_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_29 (fun _ h1 h2 => treeBlockF_at nb_9_30 h1 h2)
theorem nj_9_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_30 (fun _ h1 h2 => treeBlockF_at nb_9_31 h1 h2)
theorem nj_9_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_31 (fun _ h1 h2 => treeBlockF_at nb_9_32 h1 h2)
theorem nj_9_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_32 (fun _ h1 h2 => treeBlockF_at nb_9_33 h1 h2)
theorem nj_9_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_33 (fun _ h1 h2 => treeBlockF_at nb_9_34 h1 h2)
theorem nj_9_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_34 (fun _ h1 h2 => treeBlockF_at nb_9_35 h1 h2)
theorem nj_9_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_35 (fun _ h1 h2 => treeBlockF_at nb_9_36 h1 h2)
theorem nj_9_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_36 (fun _ h1 h2 => treeBlockF_at nb_9_37 h1 h2)
theorem nj_9_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_37 (fun _ h1 h2 => treeBlockF_at nb_9_38 h1 h2)
theorem nj_9_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := block_join nj_9_38 (fun _ h1 h2 => treeBlockF_at nb_9_39 h1 h2)
theorem nc_9 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1273 (dagTraceF m_9 s_9 7 f_9) cur_9) i = true := nj_9_39
theorem lb_9 : LowerBin m_9 s_9 g_9 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xff00ff00ff00ff0
def s_10 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_10 : Nat := 0x1100530031007f0
def ep_10 : Nat := 0x20002c000000420000004e00000000000000000000000000000000001100030031002000110050000100400
theorem epk_10 : ep_10 = edgePack 0xff00ff00ff00ff0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa805402a01500a025002801400a004e0a7013809c04e02509280920c90248124092049024811448a04406201100860a9680d0001 0x782603a1101c0780d83405c2002c0c0140b8098540481e0220d00f0500585c0282a012130080880182400c0a05a5682c2ac1594e0a8a10524e82826c0292d0089504a4982324a1085e0802d03e1581a0a40c84e0602502a118100840703e0341d0180d8070640302e014168080780203bd034fe3da5f0cd1f5f687a8a4fd0d25e5291f1a48781a3fba91dda08deb24674d14fa30a5d0251e702873093f9309dc324de03266f192f71895b5e49d70246b484f57025aa611d3e0869883f4801da160dcf30666e02f30c1594e09c850463601f14c0d85c05c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xacb582b0522a41482714a2903202404618c118211401230384700e0144204400801001082002104000400000 0x868b1091420926402407e098e48f1e0123913c62078c40b938113423c68278c48e018160302c9e4bd3896a492b482528a49d10929f1233d2427647ce88e9c11cb72386c46cd48c99918b22305e25c104b580170602d6003cbc0652809230114402858110b80a0f0144e470980b1201622048 11 2047 5 31 11 2047 19 524287
def cc_10_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x88b10220440881102014007c2e89d0134240480900c3180300600c0180110200400800080000000000000000 0x3105cc2153003cbe0d0b81cb4172c8541e071a238728c3592ed44b579250448b485ed016b3856c814b184ebc12ae846b810ad83eb00eab836ac0caa8265e096a01e040769248a291280449ad7263509697252508e8e23234 11 2047 5 31 10 1023 18 262143
def cc_10_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0140270ce0983302604829012024044288108600c00800f845d0810c2180300600c01800180000000000000 0x3f130f02479531e14475571d15450170fc343c0f2095e8156a01567f549f94e7d529f1467b509e93e774e9d936734c9512e054b5c85a71159c04e6f109b83a6d0d9ac2a6a0a4c02605084c01655054981424091983c650d0881c 11 2047 5 31 9 511 18 262143
def cc_10_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4348280d009c3382704a294128240c809012022144084308200c007c2f81e0bc07421e83006000600000000 0x27c1e4e83c9b0913213260224a83c920b9221523c204681c03068728c00c0a53239a54634856a8cab5094ea0285144f6189d4f1369c26b3417a5c2d4b056940a52613a4025470468c085160fa281ec482e56055100981c114381e8603b089220d2228044 11 2047 5 31 10 1023 19 524287
def cc_10_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d0524a03402804c298130250c8190120230c4188110210c20802f85e089a1001842084008008400800 0x5fb5cbe6a17a572f0a858a34b9271704d2d42655824b14a078092b41e55a4003278060f305af6035abb6ad74d4adda75b34ab468d66d0ac92d58256a847d0e8f6bc9ebb9393626b5c4c6b02555046a907d160f6a417540299e04538085b40f140123904936052881a47814 11 2047 5 31 10 1023 19 524287
def cc_10_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18c159a5615605415215014e14e04e04e04a24a04624414214204204204204203a43a03a036236003a020001000000 0xb52695a093c9ad78b56f04bdde96bb92b75a52ea49dca92b912371a42c447d148f4ec96f1129e124ae6487802d6f856de09dba10b5c1d6b039a906d140c6a41363825340491a05288264f8249d069a80b34c12588349b0391a0e23c0e6605ccb0a9940b324121a2380f041b68e76918ec94ad828dae4fb589ed413586264dc4b8a4916a85ed20b5a215b40296784ece0959a11b202163836a806b8c0b96015628260d0458807a180ee1044 12 4095 5 31 10 1023 19 524287
def cc_10_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8b50290d20a0340280500947282409982c258091120240480900e21c0380700e01c01902082104008010001 0x8183c810348082c800247f81c01844478307c2387ba300b820018147e14d7a14a84946839456e93e501323792e151228305e8285a820567f0527e84e7e04d7d83e6403a7d036460327c82e2e02a7b026080227a81e7a01d4aa344aa4861044769287612474a5c7425473928731245a84c558246115c 11 2047 5 31 10 1023 20 1048575
def cc_10_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x981302604c0981112204407c6f81e0bc0780f01e03c0704d85a0858080084100010000000000000000000000 0x23a4b91c2508d8ae46854230471172348801a2ac092206a10f2500192600c1323e8bd1e45a8ca2b45914a1869cf534d8a926b949256848b14241898a69f45247c28b121418882d43815a1a09cfd04d8681f4300e612065070316c0152a809a140990804c 11 2047 5 31 11 2047 21 2097151
def cc_10_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb1f03e07c0f81f03e07c0e4bc8380f00dc2fe1e0bc0742e05b0b606c0d81b0322640c0580300600c000c000 0xa695d9f95aa8956a7955a705ea685da604e9384aa58467f042a503ea483da383c6803aa3036a2835a20344a032a182e3202aa10260d022a081e9f81d9d2389ca349c1389b934880345a84c1f84c9eb5e9e35a9db569b35290b4e7e34d5ba3d9aa399a23571a312293d99939991353d9319704a96849868467e04186836930356f02e508223801e158127f81485034840447f8489483c94034468289815a979569714e9694d861457a1426c93a561369605e9585a950569385293046860459283e6703a92036480329182e2f02a910260c0229081e7a01d 11 2047 5 31 10 1023 20 1048575
def cc_10_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e38a257a5605225015004e14e04c14a117a1601221201011000e10e00e00e00a20a0062060041040040040040040002 0x2c04715f230110102540f1620696815eb38aed505567e2a53014a888a33804f9482647212e1689159815aa80ab6504e9582559011a0a0856303e6901d5880d92e0656102e34015578098400455d01e9f80ec3c11220068c20442802200cd70060b95445ea0a2ed6cd76786b319355ad1a8d64975de4b2bb255ac128d5c575022b249155ab0a8d5417a9c0bb5504eaa024d4410a9e0832f03a8701b37c0b9460447101e16009548172900595005c0182a2c40d2800394004aa40232540f28007803014 12 4095 5 31 11 2047 21 2097151
def cc_10_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0440e2011008804402008f827c03c09e00ec17603a04c446003001800c00600300045018208104001040800400008000000000 0x600902fe0997e040be0ae5ec552f403179014078140f00900626976038018920e44c35c6b5ac356d51a76a0d0b4c4bda5252d212568491aea47b7323acf91b6748d7322bd9815dc98ae64456b1e2ad8e155c40aa61854b0829d8114abe8a35e050aee27d7513dba0975cc4b5b4072a50313980edc8066e202a07011aea2f5351763e69b6f349b71a2cd8d058249b6d249b6122bac9049e29b6b149b50a29fc506d00b567059aa82b534146aa08d66045a9022540151fe0709b030 13 8191 6 63 11 2047 21 2097151
def cc_10_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8b1b0b0b09489888888886c6861605249484848484124201918111010020000 0xcf13ccb254ce248cd848cd044c9154cba4acb246ca84aca046c9154c8150c694cc395cc5340c694ec6142c593ac4936c395cc2938c195cc1154 8 255 3 7 10 1023 20 1048575
def cc_10_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01602b0d60ac1582b0560ac1316604a1903202402143c2780d11a0302600a11402043845108110008c10001 0xde89a6e9163728a1b824cdb8266d8100062780313ce11af704d6b7e6adbe352de1a76ecd2b6a68db4342d911f5d08f76627d7713dd98976c84a73e2459d121d881e9600e46c06bb0031ce09a6b49732c299ab234c009a6a40e34e4898d154c809262c5530a2498a134d1a28688933122a9a013c 11 2047 5 31 11 2047 21 2097151
def cc_10_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc03786f05a2b03586b0560ac1582b04e49c1382704a294128221c21840f89f03c11342004008004608010001 0x1df038d00926784d3b8071c5244c809675c533ac289d5018ea00a744063a0029ce458e6a286e09330a2598715cc90aa0d04e3c46b5e1356f01a7778d0bba47ddb23dd911adcc8cbb42bdd915aec0ab74c54ba429dcf14ae60a372c50b9426db2135e48975cc4b5b6072a60313b80ef200678e02a0d011e292271012386089c015c 11 2047 5 31 11 2047 21 2097151
def cc_10_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8191310e20c4170ed0da0b41682d0505a01402804c2943282504a08c508a103e2782f01e005c08008400800 0x804932002447fc0a1fe0247005719c23c7ec0a1fa0246f44d1f725c7d89518023c7d40a1f40247c40a1f0024700511eb4506f45317623c0f0091dc1295d84840f12c808979fd25a7f0959f92527e0939f324a7c8919ef2427248f97523d7b8579ed1527b0529ea1467744e9db1396cc4d9751316cc499ca1250ec0b5e902a7a00a5e7028798099e502579009056021714571b8134 11 2047 5 31 11 2047 22 4194303
def cc_10_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c0460208b0408201d90e807013801b04d806c03601b00d806c03601b00b0a5802a09500a805402809400a000140000000000000 0x8811621f4508789321d2400fc1324745e91916a4445990d1623e4568f514a3b4518e51422834e81cd363624e8d49363324c7cc925b52458c090a2f2418b89022c15a8a855a2914e82c5362913e8a04e6171328544c5ea12e68448a2304e8881362104c1781243e04587010a1b0418681021814c8585321113c8404d20f12c8380620d01400c510031248289360624a85c91a1524585057a1315a84855a0c15282c53a0a14d8244f9cb13a8204d97813281c4ba0612d1ec0760501981005410011 13 8191 6 63 11 2047 22 4194303
def cc_10_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8ac0a00dd6c2f170b84aa090072381c09a482412082401c8c45228140a05005000000000 0x23c45c908972412509001723f0508b45622b1348f0d723725c8c49422605c87c1422d13a8e84d9eb12e68c48a384588dd1418024c8941321e0406f44d1a21206884aa341268c9162314506e09322404c8741022d4508acd400324c00c532274588991401734c89453224140 9 511 3 7 11 2047 22 4194303
def cc_10_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4380700600c01802b2d60ac1582534a094118a20c40881100ac140280500a00a51402800280000000000000 0x8604d2161449709225b24483c5225a0489641123c458915141b824c6009003f04c05c102530289480918513098096a5f25697893a5d24d8a0916062427b08f9a423296057a5715a95855a5515295051a281459444f9cf13a9404d98113293c4ba0612d1f40764e019934054180119151724b248928912490489201124535c8e09723225089c17220050 11 2047 5 31 11 2047 22 4194303
def cc_10_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81e87d0781e09b87706c1d81a8750681d01a01cc380700e01c0380700e0172ae05c0a89502a05400d000800 0x9f85727c15c670921c52440881205004400c552454506404c003124a011667f4519e49767325a9f495a7b2557b48f9a52329e857a7915d9e053a5514a9dc51a0c1429d84f9d313a9d44d9861329d04ba7312d1fc076720199c40541a0119b08e26b2348ac4d26a0389a40d26725c9989526f35e9b8d6a6d3569a0d4a4f34e828d35bc23d9948e6642357bc8c65e14a97452629146828506291369504d44503d98c0e6620351700c60f124 11 2047 5 31 11 2047 22 4194303
def cc_10_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05c0ee017007903b05d80e81720b805c00dc16c0b601b00d806c03600f307803a09d00e027003609a04c826403200160080001 0x2234ca7c4e29e134a3d17a7945d91cd36b1349ac0d1668341abc976ad255708936ac24aaac926a9248aa091aa7245a94911f9241a5856a95159a1455a79151a1451a941457b84b9a612213c136a204aa84126a0048a7411a9c045a6c110640418f0512982449f85127c15483c4e23c458a6516697451a5897a9525da109567325298092a2c246a5055a84155a4c53a5714aa4851a13142a444f9d913aa404d991132a3c4ba7312d2040768e019a34054200118ac4d1922546491400335c00c5728445e9d11768b35d9b8d663e355a28d468925d7f4965bf255a209468724da189168515e9e85768514ea105267d1429ec5065f13a8a84da8305d1a016449055a0814645144 13 8191 6 63 11 2047 22 4194303
def cc_10_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0341661cc190710e20bc5706e05c0534a01402614c0888e1982300508718a21401883006000600000000 0xaf8972bd25400c8d1802302ac091df1296a44848d12cafcd36bb34ab38d1acc345b2c97ac825ab1c95ac1252b0093abf24daf08fabb23d7784e5a81317bc4b6ba129ae44957812138c0b6b802aadc0a6b6028ad409ab4025acc0908c02161d152aa248ab8541c5244a901229f044aa8d518725c65c936aa245670d72a3038a780d1c015c69c482a614e69c50aa4248a8c91050044 11 2047 5 31 11 2047 22 4194303
def cc_10_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8160ab0d41a8150290d20a41482714c1981300cd1802c2580a0940280500811002004008010020019411001 0xb78d42d503c00c9300324c23cd32d614ab54518b504cb9d17ae645ab8515ae0452b6cd3abc34db7c96add256b7093ac024db708fadb239b388cacc231b68535cf1496d4516d9141b6013ad704db50130ce0492d0116d3042b48106d1040b3c932cd24cb280a2c9024b188f2c5128b10492c3028b08091851386f44d003244 11 2047 5 31 11 2047 22 4194303
def cc_10_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81902e25a1b41682d05a0a49406804e19c13064144288110220440234400800c2180300600c018011010801 0x2f94a963248bf8245fa112bd4a97d24abe5235f012af708d5ea54af92e57c970b50984784023414156093026b580b56c01a75fed36db68b5db42bf12f5f6976f64b97aa5abd12b5e6956f24a978a52bc1235b6916ef47d5da3d7cc96ddc4a6ed24ac092139416dd80a6eb04a48021ba4245d0112e52b972150b8c2e5c4142de4696b04c 11 2047 5 31 10 1023 21 2097151
def cc_10_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608608605f45e05e05e05a25a05a05a05a05a05054e14e04e04c14c04c04444404403c43c03c009a061041021001 0x646d771f6b593b56c95aae4897b234bb9124ebc52564291ac14859023ec7d1ebf24b71e2538e925618909d60b71c0538d82525010e304e3172696f234c509c6264d312071888346f49a30a8f1b8478d5920c2c1e6140c23425cd5922c201760e08b196bd8b35ac55ab620d4aef69d5fb4dc01255fe926dc48d5fa41b711b5e08d5bc27b8793ac389ce1a4e30c26d84935c189a3964c5e0252d51212dc1ee0a0e70406a64031b191a5f2932cf46966a44 12 4095 5 31 10 1023 21 2097151
def cc_10_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8214102002f437a03b09d02e417203901a88d406a03111802b825c02d05488a4050086883001410a004041040410200100080001 0x2bd35ccb85418a240cf48e32d150cf04d00335cce80d00325c641171c52546b448336058cd4151ad14aa9851b3304acc8119c015cab8971921546284d32e349cb4d06ae14d630514b1034ce117b2045dd08d7716359b84d573f351cf8d273b341ce497b2425dce493b38249c9c90b25241c048eadd236cdc57b3415dcc4571d91596fc55730152cbc5472c150ab4536861457844a5ac121cac174d20592ec1572a0513c40b4b0025ca09732625c26c120c204400c95003234 13 8191 6 63 11 2047 22 4194303
def cc_10_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09629609419219209019009008c28c088251c5004c24a14624604604034004004003e13c13c009a061060060003 0x2be354d744d2be45061c570c204426cd333a134d4052b3a146d2117b2345dd78d675c351b9cd375b349d68d1710341d3c96b4e259ce495b23251ce491b4d245abc5768715570853759149d60515d31413041375704ad5812755048d5011b53045d48110d0041ca091350044c98951c015c640542c6238d304e34b1346708c09503cd3cd7b4e35dce0d571f352c08d2adf346d3495b38255d2893af524ad2491ac8242d208fb1f23d7884e5ae1317f44b747129d18495911213c80f4b20353bc0b745029d1009497021af5152de234d040e340034 12 4095 5 31 11 2047 22 4194303
def cc_10_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x980c7162850c27c2be01f00f807c03915c80e407203901a0ac825c22e01700b805c02915480a405202901480a40482a401200024 0x3344b788d377138dc84d36d038d980d33d354af8972fa24dcf4916c623cdd84a371124db00a365024ddc8e3762348ac4d36b038d900d20f23cdc84a371124da80a363024914d4298158a609263a241d745373c145db48e36c234dac4e36a1344400d0ff23cd984a365124d900a363024e011777e45ae1115b82455e04d7b8035ddfcd3b7e34dd709773b255c408f77d23adf08e77b238de88db79235de08d2c1231a5c5667f1519a04f77513add04e773138dc04db6f135db84d20c1314d80f76903ada00e767038d880db61035d800d0fe031 13 8191 6 63 11 2047 22 4194303
def cc_10_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f8393701e01c03616c0d81b03606c0c4b88310338602b85702e05c0b81702e00e81802084004208000800 0xe0cd52c6238b788d20f1388ac4d0ff0384400d2bd254e680f3990308f0d639623ce548c39403ce4c0c39f45ee791778d455df914b9d356e34d579c34edf8d375e25dcf89571623de6c8e798235b208c699159a005466e13de5c4e79213584c4c53c03de440e7900354140c40335c00cd738d45edfd1778e35ee04d778e34ee34d2784342e08d078c25dbd4966e1255e2c9478a15d95c5663e155e245478805d4ac16519055e1c1478535ce0cd7003354 11 2047 5 31 11 2047 22 4194303
def cc_10_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0b82a2a82a0a82a00d001 0x3a714ce985039c45ee011779f35ae78d678e356e00d478e346e74d16e724dea0927a5245bc49064714de90527a31459545051f04de88127a104549c10785344 10 1023 5 31 11 2047 22 4194303
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_10_29 (Nat.sub p 928)) (cc_10_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_10_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_10_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_10_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_10_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_10_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_10_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_10_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_10_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_10_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_10_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_10_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_10_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_10_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_10_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_10_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_10_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_10_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_10_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_10_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_10_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_10_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_10_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_10_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_10_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_10_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_10_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_10_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0x1d0a49e98a674c503a148bd0949e84a2f42127a108a00b4fe422f721177906adc834ee411cf320f399061c8235e409cf268f393461c983ce4c187204d790073c8035005a5f0ed3b87693c3a5de1d28f0e577872a3c385de1c28802d1f856b9b0456e0dae6c1157606bdb035dd81a76c0d3760475b0239d811c6c08db6046bb0234dd91c6ec8d360275b0139d809c6e24a371249b0136d809aec04d36a471b5234da89c6d44d360075b0039d801c6c64a363249b1828d8c126c00db6006bb0034005a1ea4d675d269a9351d49a4ea4d1752293a9145d48256a412752091a9046d4822ea41100149fa8044d11af688d77444ada5938d2c9a68893b4448da223ed1094e8849744053a202500525e54d7740071a0034ca9a8e54d273c4719e134ca9a0e740d32a49d95249ca8af66a163350a99515dcc82566411b2a2b995152ca8a8e5ad272d68395150ca82ee541440148f9425cc6dab64c9731b6ab8da5ec6d2ee3693b1b48d8da3ec6d1ee364a71b24b8d829c6c1280290f046bd8b938c5c9a608d6b046ad88938c449a6220e31106982352c109d6084e70427182136c281e6140c30426b8382ec1c116084d304073820350051fdd6d6aeb6ad75b4ebada6dfa122fd08975a5ebad2edee92af748d7b84abdc235d6972eb4b575a56bad2add6952eb4a575a46bad1f5d64a6eb24b75829bac128028eee809174044b462f5a316ae22b971150b882e5c4142d18ad68c52b452d5bcd42d14ad68a3eb451cda2536d12836884eb4426daa52ad528d6884cb44215a2106d108000a37b3d26566d1acd49959b45acd2f5920a2c904959a5aacd2b5848f2c225161124b0814584092b34a559a4eacd26d7a972bd4a959a3eacd1ed664a6b324b5982aacc14d660a2b304d59825acc120028ce9b6934db45a6d2ed5c5429b4ab4da4aa6d24d549169b4914da46a6d22d4c53a9b48951a48a8d2253612a9b0934d848a789c53c4d29b08d4d845a6c2200253e8d8b34c244a3628d1a97a8d4bb46956a34a751a51a8d27d46936a349751a0668d02a0094ba09aed04d46824bb41251a0926d049168229d41149a082ed041440128f38c599c628cfc572714ad3e15c9c52ace257a712bb3894e9c4a34e24fa7126d3892e9c496ce20667102a00943989af4c4d6a626ad34a389a51a4d20e269069313529992e4cc95262473312359881ccc40d40127f26a5a9352b49a93a4d49b2ca48965224b2122590892695e934ad49a55a4d2a526946948144a40924d27d269369349749a0664d02a0093b92124490912480912404486a2f43516a456b90d45986a2c47e9723f4a11f85c8fc2843515a1a8a51e35c86a28c744da1a8a11bc588de2843493a1a49b1a12686926463162318a10d24286920c349022d8a10d15a8ada843455a1a27d0d1398922c4491422429912140868274341361a0990ec588762843a9321d4810d04286820c341000126f0c14c8112342c5320448b0215e810ad40855a0d279069348349641a0620d02902152810a74085360427d02136810974084b6040330201500499bc8979fe498ff2447f8143fc091e44b4f22567e8143f4091e44a4f224e7d12e3e8951f4050fa024791253c8919f0050f8024791213c8579e42a4f214a7ae283c8519e4054f2029790143c8099e404af202400497b8ed69c76ace3b4e77c1c38ed09c747cee03871d1eb8e579c72b4e3956750a63a8511d4030ea01471ca938e539d0030e801471ca539b161cd8a0e394671ca138e4d9c725ce381971c0a8024adc3488e184870c22360d79b06b4e015c6c1ab360d49bd268d834e6c1a536d161b68a0db24c6d82636c101b068cd83426c0973604a5b007ad803100493ae2d69ad4b8b8b566ad1a2e2d39a9070b8b4269d222e2979714a4b8a4a68a283449317148cd013c5c51b33c4f17146acd24866824334111712bcb895d6512532891994094ca0465c4ae324551712b4c81505c4ab2e25558929cc49426249d314d018926cb895461cae2e254985270b894e608ae30455171294bf2405f8262fc1017128cbc95c5e4aa2f206179028b89425c49f2ec0e17127ab892e5c496ae20657102a009235a9a4ad4d156a492b52455a8a4ad45140109eae95e574aeaba1595d09cae8465741f2ba0d95d05cafa3857d182ba0995d03c0084b551aeaa8d45544baaa251550aeaa85455409caa04900423aa41713f2aca805c4fcaaa7e1793f0ba9f84e4fc2327e0f93f07aa40464fc1e27e0d93f06a9f8344fc1727e0993f03ca003c4fc0e80210d326bc9935a4c9ab26e8e1374689b9384dc9a264d4932472992354c89ca644d40107e9095a484ab2425392129a9085e4842d2421592807894034484292421192107c90836484172420992103c0083b4322f2191691a4b88d250468ae2345410c8ac8ba3845d1a2191490c49a86241430a6a185050c0b487b5043d282181590c07c860390041ba14130f428c8404c3d0a29e8178f40b47a0563fc1e1fe0d0ff0587f8243fc0e1e8148f409c7a04d3d01f1e80d8f405c7ba383dd181e8098f403c7a01d004199bad68dd6ac6ea5e3752d1ba958ec25076124375291ba938e64b873254398941cc490dd4946ea46375211ba4a4dd24a6e85a3742b1ba138dd0840082f3111c9888c4c4294621463109f1884f4c40bc6982c34c12188168c40ac6205231027188128c408c6485c3242a1920b0c9048620423101b1880b8c404c6201e00415984110a86bc5435a2f1ae178d40bc2b85e1502a1ab150d48b82705c1342a1a7150d28b5098543462a1a1150968b14a0542562a09e9504c4ad0785404a2ad20150118a805c540290041390c8e4864624315a218ab1440d08629c4314227c1e10c4d89d0784313526c2410c178980984c0442182d10c158950784305221827122170910a84304a23c2010c1188d038430422181f10c0f48605c430262180f10c0740104641a4820d220da5786d2b4369561b4a90da5386d294369461b4a10da4f8782983c1441b49d0da4d8742b83a1541b4990da1686d0ac3684e1b4210da0e86d06c0081f150970a84b4540bc2a05a1502b0ca0f0650682a052150270be1705f0a82f83c17c1a0a81285408c2a0421501f0b2170590a82a03a1501b0a80c85404c2a01e0040d8a092050488280440bd2f05e9684a6b8253501292e0949402f4ac17a521191c08c8d02f49c17a4a0fe2c07f1403f4981fa400fc2605e9182f4841e0240bd1f05e8e83927817a390bd1c05e8d82f4641a13c0bd1885e8c0314701781e0bc0c80205c022b401156008a700450802274011360991c04c0b00224c1202c00892844120020bc0105a0082b0361301b0880d83c06c1a0041480209c0104a0582002c0c00208c0885c0442a0220f0110680104203c140040f802074010360202e0101500809804044008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 937 bds_10 (dagTraceF m_10 s_10 7 f_10) (cur_10 0) s_10 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 64 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_2 : treeBlockF 64 96 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_3 : treeBlockF 96 128 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_4 : treeBlockF 128 160 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_5 : treeBlockF 160 192 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_6 : treeBlockF 192 224 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_7 : treeBlockF 224 256 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_8 : treeBlockF 256 288 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_9 : treeBlockF 288 320 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_10 : treeBlockF 320 352 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_11 : treeBlockF 352 384 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_12 : treeBlockF 384 416 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_13 : treeBlockF 416 448 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_14 : treeBlockF 448 480 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_15 : treeBlockF 480 512 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_16 : treeBlockF 512 544 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_17 : treeBlockF 544 576 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_18 : treeBlockF 576 608 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_19 : treeBlockF 608 640 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_20 : treeBlockF 640 672 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_21 : treeBlockF 672 704 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_22 : treeBlockF 704 736 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_23 : treeBlockF 736 768 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_24 : treeBlockF 768 800 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_25 : treeBlockF 800 832 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_26 : treeBlockF 832 864 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_27 : treeBlockF 864 896 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_28 : treeBlockF 896 928 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_29 : treeBlockF 928 937 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nj_10_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_1 (fun _ h1 h2 => treeBlockF_at nb_10_2 h1 h2)
theorem nj_10_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_2 (fun _ h1 h2 => treeBlockF_at nb_10_3 h1 h2)
theorem nj_10_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_3 (fun _ h1 h2 => treeBlockF_at nb_10_4 h1 h2)
theorem nj_10_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_4 (fun _ h1 h2 => treeBlockF_at nb_10_5 h1 h2)
theorem nj_10_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_5 (fun _ h1 h2 => treeBlockF_at nb_10_6 h1 h2)
theorem nj_10_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_6 (fun _ h1 h2 => treeBlockF_at nb_10_7 h1 h2)
theorem nj_10_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_7 (fun _ h1 h2 => treeBlockF_at nb_10_8 h1 h2)
theorem nj_10_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_8 (fun _ h1 h2 => treeBlockF_at nb_10_9 h1 h2)
theorem nj_10_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_9 (fun _ h1 h2 => treeBlockF_at nb_10_10 h1 h2)
theorem nj_10_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_10 (fun _ h1 h2 => treeBlockF_at nb_10_11 h1 h2)
theorem nj_10_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_11 (fun _ h1 h2 => treeBlockF_at nb_10_12 h1 h2)
theorem nj_10_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_12 (fun _ h1 h2 => treeBlockF_at nb_10_13 h1 h2)
theorem nj_10_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_13 (fun _ h1 h2 => treeBlockF_at nb_10_14 h1 h2)
theorem nj_10_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_14 (fun _ h1 h2 => treeBlockF_at nb_10_15 h1 h2)
theorem nj_10_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_15 (fun _ h1 h2 => treeBlockF_at nb_10_16 h1 h2)
theorem nj_10_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_16 (fun _ h1 h2 => treeBlockF_at nb_10_17 h1 h2)
theorem nj_10_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_17 (fun _ h1 h2 => treeBlockF_at nb_10_18 h1 h2)
theorem nj_10_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_18 (fun _ h1 h2 => treeBlockF_at nb_10_19 h1 h2)
theorem nj_10_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_19 (fun _ h1 h2 => treeBlockF_at nb_10_20 h1 h2)
theorem nj_10_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_20 (fun _ h1 h2 => treeBlockF_at nb_10_21 h1 h2)
theorem nj_10_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_21 (fun _ h1 h2 => treeBlockF_at nb_10_22 h1 h2)
theorem nj_10_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_22 (fun _ h1 h2 => treeBlockF_at nb_10_23 h1 h2)
theorem nj_10_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_23 (fun _ h1 h2 => treeBlockF_at nb_10_24 h1 h2)
theorem nj_10_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_24 (fun _ h1 h2 => treeBlockF_at nb_10_25 h1 h2)
theorem nj_10_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_25 (fun _ h1 h2 => treeBlockF_at nb_10_26 h1 h2)
theorem nj_10_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_26 (fun _ h1 h2 => treeBlockF_at nb_10_27 h1 h2)
theorem nj_10_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_27 (fun _ h1 h2 => treeBlockF_at nb_10_28 h1 h2)
theorem nj_10_29 : ∀ i, 0 ≤ i → i < 937 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_28 (fun _ h1 h2 => treeBlockF_at nb_10_29 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 937 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 937 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := nj_10_29
theorem lb_10 : LowerBin m_10 s_10 g_10 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf0ff0f00f0ff0f0
def s_11 : List Nat := [0x505505005055050, 0x303303003033030, 0xf0f00000f0f0, 0xf00f0000f00f0, 0xf0ff0f0]
def g_11 : Nat := 0x10f1030030f50f0
def ep_11 : Nat := 0x20040c00000000000000000000e0020000c00a0000000000000000001001030030000000100100000005000
theorem epk_11 : ep_11 = edgePack 0xf0ff0f00f0ff0f0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xf0ff0f00f0ff0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0640b201900c806403009800c005e0af01780b815c02e01700b805c02b8b5c0ac0d602b01502a60d3029034809e1ab900d4001 0x3e1300f01c038d500da5c0349500c82802e1300b044028950099300221700805401e1300704401a0b0018240121700405400a0d00284400c550020440060503235d0c6d543124a0c09182ca3e0b08c82b95a0ac5582994e0a45082893a09e4d80512d0044a8269260964942485e08c168228560801481f04e07a1341c04c06c1281804605e1141004403a1080c03e02a0e8090360180c80582e0140b40381e004076c6b4fb00d2ebbb47a9ad0e9f24fa4e9368da4ba0491e6ea4599890e5ba3f9348ee3e2378668ce1094f81852dff1477b450de393f7504edb793767e4cd7812f5a04ad4f1274e248d3204f4a012d2084745810cff03f3d00ecdf8373460ccc602f2ea0aca38271e608c6501f11c06c3281700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe970781c0e07030980b8dc2e161b05822af2783c1c2e070381c0e068b41a0d060b001800 0x39144fc4e37044f0937b245e84eb9136dc1134234d51633450c8102603cc40c1f04c10072d2349c092302cb8d26c341ac936a245a412a8046980fa5032900aa20261006a1016 9 511 4 15 11 2047 18 262143
def cc_11_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f1f0f0e9ccc1b2a9a1a08b7a6a615250424039383130302220202020200400 0x2f244b6912fb54ba912e124b40909824521125014500d13824aa4d13044a80d18844640512044320511834a04f1104442112702c980b25048901323844881321844840f20834 8 255 3 7 10 1023 18 262143
def cc_11_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc7b07606c0d81b0360625c4188300e00c0168ed0581b01602a1540a4348280ce1982668a10a510220021002 0x81458804507f04c690147c25c7b2547a24c79244780247513c7315c721546d1247012c6e2546d1306b02c691400302c0302c8d35d8c3558a25e8925a86256852528324e8224a7e2467d2427723e7623a74236712326f13a6c1366612e0712d6a04a680466702e0b02d6701e660194d0124b0113c04c2b0445f23c3b04c2a0441c03c140343f0246114c3903c5e2345b024 11 2047 5 31 11 2047 20 1048575
def cc_11_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00d00c82c80c80c02c00c00b43b40b40b40b409c69c09421601401011000c10c00c00c0042040040001000000000000 0x9e4b93a9526c2e4d054986b92ed51d49e4a85c940a926132482236824190383e130dc226435dc66ab8a92b11235fa3ebe4657a52aeca35d12eb925acc49408915c05eb70bb6a172d02d59856b20ab54152a4295404ea50954811a7c214e03e990752c0da4419480266604b1e078080eb71348b08910d721da842134 12 4095 6 63 10 1023 19 524287
def cc_11_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x90622845e3709b16c1a1681825c5705495054141501404c5302e0921c8701c043100401004010004 0x38024ae2a83c052b4225e134ac0a8a8132ac2a270144c048101526126db245080a812170180e56824ad049629365d22d813aaf26d5c0eab01b5581e0602412171280e421341e0714e172982a1901ca30b944152841e50034 10 1023 4 15 10 1023 19 524287
def cc_11_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f83f07e0f83b9f60ec0d43a8350662cc198311620bc5706e05a13fc780d11a0286484618a114020440004 0x1b69137daa6f25cdd4a9b893369220692878048264b35d2a6a95cd42a9a25722c2e679347f068d6051e01e7935df16abe08ebb91b7695eec2b5d655ba0a97394ee2295c251b80a16c93ed8275ac4db4c994792e0a25ba416b402b6704ecd085980eb2c1b5d02ab9052ce0982810b38169002b30173242a61a3cc70b92e152c02a5e134af0a908133091a61244c36a98291300923a824 11 2047 5 31 10 1023 19 524287
def cc_11_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f80f80e45e40e40dc2dc0dc0dc0d034a24803c33813412c22812802802802802022002002002002001040c1042001 0x7f85c7f0547e84c7e0440682c7d24d7ca457b0447a82c01814a2b5da1b558593d7a13aa09369f9359f05e9e85d9e05c9b05a9a8569a05598854958529504e9384d9204c8f04a8e8468d0458b044878428603e8583d8502e8282d8082c4882a800267d8257c024060227b81e7a01d77a346f93c6b934069242d92c77a542d13c458447513c749347315c729547213c719343f84c1f92c348146da34 12 4095 6 63 10 1023 20 1048575
def cc_11_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xede8e8e8beb8b8b89c9898989898986e68685a51505050505026202020040000 0x9185c91054908449002c8f8248e05c8d8548984c8302c7e0247b01c8ca4d8c2457b02a8b8268a85c8a0548984c8902c888248801c8725c86a54018348485c840548384c83044368247a81c8224d81a457a82a81026 8 255 3 7 10 1023 20 1048575
def cc_11_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8d5c2c0c0c0c0c09d987570706260606060603d383838151010020000000000 0x9d8549484c8e0448482c7f82499a4d992459d8549d04c9c8449c02c9b8249805c9404c8d8448402c7f02499a4d992459805c9784c970449682c960249485c94054908448382c7e8249324d92a45 8 255 3 7 10 1023 20 1048575
def cc_11_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8218208207a47a07a07a07817807806886616606606606226206016006005c25a15811de1c0125120085080023020001 0x993caea5cae2543c02428010ac244ad24daca45ab94dab145a703aa58362801aaa8163a93ca8a4da8245a713ca6240a582c0193c0183cb935eb8b5ab6356b5b52b434eb3b4ab1346b0b42b025dafa55a423e7ba3daf13ead93daa13c6c1393a135a9932a9131a7930a684aa5046a483e8603da482ea4029a08229f8216581e27812a30549304c8c8448202c7d024a205c9284c8c0448182c7c8248b844a103c8101ca003c 12 4095 5 31 10 1023 20 1048575
def cc_11_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0360682d0190b20621acc8e9102203c4780f01e03c0780b21602c0580911202404809012014820421002 0x2fa8b17c4503a89e04c4c0320413005c9d82a44c132420880d02c3681262cd77146ab8914ac40a361c4fb0c27b481357a0993304b8a22458505ec202d60c15b040a57f04ebf0255ec11af408579036a401ade00b932055770260a8115d8079e803b74148b98a25c0d72de6a16e15cb68a85a84e2d226966458b2a28590532c62814c024ad09e5444c2b227950130 11 2047 5 31 11 2047 21 2097151
def cc_11_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb05586b0541a05386704e09c128a504a0941282504058010006d0c0180284500810c2180300600c018030003 0x99a4d9924586a548725c99a4d992458725ccba5ccb254c9a5cc9254c8928c8124a6024d135dd0b55d025ecfa5dcf25ccea5ace256cda55cd254cca52cc24ecaa4aca246c7a42bb23e85a3d3b92dc7129c692569921c383ac3039a483685831a4826bc82588014a1024a0034c0938c013488038 11 2047 5 31 10 1023 20 1048575
def cc_11_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4158ab0541a8148690520a4148290520a4148242c4284308210420786f01d0ba0702e01b087808208410001 0xd683cd4834de04cdd04cda83cda034d982cd9024d881c1f9384213401844d6b54d625cd5a54d4a541902001814df35ddeb55d714dd214add946dc9456692e29122dc05edb85adb056d8052d784ed704dd503ebd03ad403687832d382e4f82ad30260e822d281ed201da2254a325c86a54 11 2047 5 31 10 1023 20 1048575
def cc_11_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x820c102080f447a03b09d80e037003801b04d806c03601b00c066003001704b805812c01504a80520a9014809c24e02509202024 0x3be6b9d523dee91af1c0ebb806dda458eaa28759163b08a1cd234eb1ac754d43a64b9d2254909227444a3a02494c024909a07349506e288690141b9a02f00638e8a1c5350e212800c933840480304cf3a2f79916bc88b3e2458f0a2b78114bbc8a3db450e01a7694d37b24bbd7255ea126e54926c448bcf241e711ef308d79629ae21493f0a2f285079227bc8135e302d70c15b8209daf04de081f7000e776065b9031c40155280997603468016 13 8191 6 63 11 2047 21 2097151
def cc_11_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20c00c00bc1bc0bc0b42b01ac1ac0ac0a42a40a409c29c09c09039008c18c08c01dc1811801801411400c2081002000 0x8acd7a2835a89cd5a223527a4d39ae34d8849762025587c9361d2455a08f61923985c8d58f2318585361414520c4f61313a8484e60b1388284da061357fc4d0e01317e0129f7049704119ae0417040d9f0035338078530126c4051f91346f00d1ba0446c4121f502c7d0091df458795141ef25c7b895110028078061fd35d7f0d55fb15a7e8559f814e7dc535c01456905098913a5344d8bd12a1a8499f605e7cc169f20567c4149f0046700115ed03e5f80e9ec0364780c9eb02e2940a9ea0260d8089e901e690075e545c794d71d623d78c8d5df45c71c161c5034 12 4095 6 63 11 2047 22 4194303
def cc_11_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x986429024090204801f1785e0709b16499060580601715c1163c8f03c0e125490240812008020008 0x20e1288789520d138870d521b25c8689511324c8609501f3448304e2150402104d20c24407c5320e2348389121124d8409160f23d8348d43a13d8304d43f24c70809208234825162074501fc130cf01c15404204124814d2603341808536011458000f8550327e40a9c2026 10 1023 4 15 11 2047 22 4194303
def cc_11_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc588b10620c03802f0de0b83702d0d62ac148a90520a414050c200400800e11c0380700e01c024a38822802 0x23f3447941110e0548c80d23b05c8e4170030547951410e25c4c8951323548c8970030149011663e4518f4d763c3558d85762d15a8e855a381558dc17a3605d8d4139f104a8d0119b00428cc0f98203a8c40d92b0328c00b8a902a8bc098400228b807a2d01d8a84e2291348988e2252348904e2231347140d2111388084d21e2448708e2182348404e20113444cd120f148 11 2047 5 31 11 2047 22 4194303
def cc_11_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42a21a01a00a00a009a39819429409029008e18e057c5605224e24a24a04a04624034003e13e03c13a138101c000000 0x434172550348ec112390549684e2591346c40e1df4584cc9710d2544ccd7255254128082634599811465f35d978d565d15e970576421558b4549fb14a718518d212e15c48a5b0569081565804e7cc12a570466dc10a5603e6100ea540364d80ca5302e2d00aa5202611808a5101e8b4075c40447140d1334509289513325c4ec9513b4509289300845422c110d101c0205724513400cd700305c90917a2e45d93cd7628359784d564e3519349759d2595b09564c25192c93649245920574ec159218556471519185264414190c17a3705d90c13a420498e810a380417e80e9c303634007856012 12 4095 5 31 11 2047 22 4194303
def cc_11_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x98198098098098096188788084284082182080149c4804804424404024003c23c03c0382380361078041040040002000 0x27a2349e89127e3549f49727c2549ec932792440640a0780249dc5500313400c49013120a70d769a3559d88f67423aa608da96235a5457a9415da4c5729115aa4055a8f155a345528a152a2453a8614aa1451a7f1429e04fa7613d9d44ba7412d2f80a45802134c076730199c80540c0114c11526b2544c0971322544c91526b24c024552681340251425145e8d9175e734d9c0d266f345888d066e25d9b49557224d9b09266a2456649066915999c5448a14d998526651453a05065d05a970166430568d81464304696c115df044988d1261144 12 4095 5 31 11 2047 22 4194303
def cc_11_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf720c0700b0ac0a86a098a6090602801e1781a26812448120388e0380e0288a0280a0280a028005 0x2cd6bd6635ab2dab594d4ac969d6434ab0da3580d0abf4bb5ea5aaed2b574956b14a951a3e9d51ed5e52aaa28d5213e9e09ed484baa32534c122a5890d440f4990723a035a7c189dc0746c02b4e954a6cae4fc4f29927947154a5c9e5245513349a99245a48aa5185727727899a4d4c922cee4b68e24b4615ca2c9e510572872a94215ca0caa5044b28103140014 10 1023 5 31 10 1023 21 2097151
def cc_11_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x902318c2128060080200801f17c1e17812c4811144101400f130ca22809124081110310c0300c003 0xaf92a578942b94995492cad9a05680d2b949d5c242add1d56a8dab329d59142ac09d55a4daa925d3f12d3bc0e8dc056b04a95603cab02255c902ad2a95584caa09a54c052a828953144aa52a54e510032795281400c9e542132a008836824 10 1023 4 15 10 1023 21 2097151
def cc_11_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03a0340661c45883105e2b8360ac0580a47480fd1e03c060cc01802c2580a09402424809008510020011801 0x282138ad88d2dc458b6d142d9018b60052be254a3057292154b50172d30540340b2ef35dbb8d56ed24abac91ae823eb9c8f6a32359d08cae615eb8456ae0156b7c54ade14eb7452ada146b5c50ad6136a8c4d6d512e9d04b4f002d1bc094d801db48066d1015054046b9254b3c122ce044af08d2b7354ad88d2c7458b19142b5254b14132c4040ab8492c2028b04092be254 11 2047 5 31 11 2047 22 4194303
def cc_11_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x92049023851428a04502281140880bd1dd06e80720b31864e3001608a0450024112009003061410a005002801400a00110080001 0x17f24dbf522dee4d2a60297ba44bedaa5f4572f92a97c14cbd8a20324b2a50283a92c3000c0b8042a604979a4dbc922dd20aaa504caa81e1700967cd773d6b59e356cedaae70d53374bd9b25dccd2e65c96b2d4ad96255cad2a64c94b2549d90a4dc792663092b1648d89245c312260e90ad547d3b23dba09d5ce4e6a426d3b131a90935ac4947705b8002abfc14df80a2f504d7a025bc412122084bf0322c811af89a504492ec09975244a64925d2092972697294cb90a25c6062e20295e134 13 8191 6 63 10 1023 21 2097151
def cc_11_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0af1bc2f0bc2f0a5a90a06539063171db1685a0645723a4e0380e0380861c4701c0701c06101800 0x32049b8fa459e91a63ad531c4b98da549e5226340a3190498ba54aa0926040a2f70493d2449e92262ad53144b989a549ed2654e493010517b0249e9224f4912a82486101917808e229371049587a46c3922e1a912ea255539263040c8ba0470b4b9852549ed2655c4930905184024c091a604913066a982a5cc112a606933014883c024 10 1023 4 15 10 1023 21 2097151
def cc_11_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xf5ba3e0b26c832097632759d074194641906419051540398c2300c0300c01d470184601800600000 0x4fcd529b4a99024cc45225fc0a2f3049883449f92a5168d33449987a34a752e63e9330e48954934bf4145e40933a49d9ca4dc911ee3a8eb1746d8aa35c351a55249abe24b8302abec131860645f0239a254a2d244fcd527c4a991a4cc512260a0a2fa04899a4dcd5256689193248b3e254cc92666291330051978249f9aa4fa9732249989a44c10145f20913349a992459f52e6549332948994028c9c124f48d3246a991a5cc892a4f2913030517c024 10 1023 4 15 10 1023 21 2097151
def cc_11_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a06a5d4198b30660cc1792f05c1b8160aa1540a81502a054098920a404808c318230441881101c301c 0x360279af934d78966ba0635c02801944d080a6b0d53574b9ab2549ed266a895003249a6018d30960d20534e49ba6a45d309d6964db420980f01cd111a6889134749ba3245d151ee868d74227ba0935db9aeedad576c69bb5345d6526ea292b6848db3245d94af6c456b612adad952d68a76b25375527d6b93ad4c9b4fe4cb5225da892d3800eea006b4f033a5018d240b690057400280e811 11 2047 5 31 10 1023 21 2097151
def cc_11_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04e06587242920480610d0808404105f06f027803c01c084a62010b144842010c1060020410004102001000800010000000000 0x37e124dfd1637d4500c8d3084144184042ac014de8537791451840ea00036bb006aab016dd88d377458dd51407f04c85453037044dc8937712458540f425035e9517ba445ae89167a0458e7515b9a452e5d14790450e00d3b5234de389778c255e2493718249b0c91786241e1056b82156e0453b5a14de044fb80139da04cb66131bac4aaaa126df013b7b04dde0130a50491f811774042dcc107700408500f5c803531006460011d3806347014dacd135813cd504d34d018d180527b144d1405344014dacd5343014da45334b018d9c53341014d9006363014 13 8191 6 63 11 2047 22 4194303
def cc_11_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb454ea1509a4c245047cbc5e0f0783a56eb04a224ae50248e87038118803218088240200 0x39945ce7c1739e050e708e39b234e1456383134df813376040e64d7398234df417375050ad88d392124e484938a23de588eb95236e508d793234e144eb91136e3d1638a450de813372040ad88d38b458e351431d248ad4912ad124de413371040ad88d38b358e28d438825ce1c952ae124e151438335000c9300314c 9 511 3 7 11 2047 22 4194303
def cc_11_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43e07c0780e47c8390720e41b8b32641c8190320640acf582a0d02a013849f12024030c600a108610001000 0xda44d367144d78523bc048eec113b713ced84d399458e8d1407f04c0c81027a234eccd53b225cec495279244a084a3b0028ebc093ad254078060690140fc483c635df14d57c434df08d17c025aefc95bbe24eef493780245d4490aed23aabc8dbba15eee456bb8156ed454bb4146e00517ae13eb744ebac136a184cbab12ed444b4c5029188084e201dea8067a90150d8047a345ce9c123a6044ad88d3a335cdfc17377050e2c8f7a1235 11 2047 5 31 11 2047 22 4194303
def cc_11_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09819619605be5a05a05a05a05a05a05a05055004c24c04c04c04634604414214201381200a40a0081042040002000 0x3124024173fd459fe9147f935dfe0d57f125df7496bf6256fd0957f315efc4577f014eed452bef146d6c50bee13efb44f7eb13cb7c4ebe9136fa04d7df134a284cbde12ef744b66705d910154e801df70067db015100047d6238f548d383134f500e3d3034f3c8e3cb234f3cd53ce25cf34953cb25407c133d935ef60d6bd7356f48d4bab34ed64d37d125df40956c923df308e7ca235c1c8c7be14aef452781146d6450781136ed04d61604d7241148303df240e7c803527c0c7c3344ac08d3b313ceb44d27a13cf0cd527914cf045335e124 12 4095 5 31 11 2047 22 4194303
def cc_11_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb31586a0d2194918a11420803001e13826c2c0d802e15069853022244070cc1180300508a012124040480008 0x8028bcf79176059aebd835973a6ab020d460392eb2e2595964ab01894602926c032458042bcfcc576010a74011497ec284fd0505df89d3821368000ba2d01644302abff0517ce268ad84d1f30123fc344746288f944d1fd82227d1547d4268fb04f15c09a3f715c7ea2b8f804d02502408b0447c404800c551f089a3f20547468a0fb0d513e92e132254578268cd4935f61229323547d44b8ae0951f08ae28b13c56c468f980d1f20223e20447ce692f94d05f1926ab82457c229af8051534026a45045 11 2047 5 31 11 2047 23 8388607
def cc_11_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d8381f00d47a0740642c8180af0de0b07602a15029c3380be1602c0580818c21042004004204200400000 0x107cd120f12241d0444f82b904c4f20889a3f71447ea2a9060151e08a435e1387328b104cd509992e27c2542666b90449514589e2bc1340100a90811660e228c1b35d8346ab06497a0b92ec012557ba4a4f00929c21234161568022ab054539dc8a54141466c42850484f97089d41013652226503c4b9ee896a6905d48c0aa3b00760700cc0d01508c022e0c4d20501c4090342668a10109509992e2922545248a1010930019ae00315c 11 2047 5 31 11 2047 23 8388607
def cc_11_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605b02d816c0aa35502a81540aa05502888be25e02f01588a034c126012048c146023011808423e11f00f807c03620168002000 0x10f85721e8aa43614c2202590f00621d80a43824d86e48b0d88f61a91ac7a35d8f06ab178d362c1a54763468e868b1cc97a3912ec7125c8d64b51a895a3492ac672548c04a517c93a2f126c5a23e8b047ac1c4b62a89545412989e25113049a25892c481244fe24263c0b62181544202987e0510e809a1c812c3402421e042a311521692a4290588480a8ae4932140244230445184b84c89509922a42d24c1160890a493614122bf235c094699090536118a2c180497e408303d179f8a2eba534d8646930c4d15e91a0c3025d85e4aab3493617124c2c24564c48306456a0b8acc021567e22a300851a0b0a288a04d8560950a81261382442604684a08b08811054820b99144 13 8191 6 63 11 2047 23 8388607
def cc_11_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xebe8e8e8d3d0c2c0c09690909090907470704d4848483a383838381510101002 0x69122892886c0922eb548b89722da548b295001a348ae9722b2548a29315712488a0a21e0248a6936292458a28f62823589c572269545044b2220188760522524d89291623a5c88c95222928888490a602488293620245 8 255 3 7 10 1023 22 4194303
def cc_11_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x94092159d5804e54e04264203e23e03833802e52a22a02a02a02a02a02052001461400c40c00c00c00c00c00c0006000 0x9082249945e9308b524d15a4922948234e8b469b2449764792d48d2569184ab2149524212745f24d90847d2088e63b11947423190029ab74525618a2c7f141784272da84c63f02697e0492c408b1f41050e81e9cc0358f64a914c4a2250924410288700491e49722e91e4521288922491000a21b8124682548ee4991d4932280944350248e04a915c4a22709244702887c0484cc93499122c702548de2511b84923681446c0248cc4b91648f22b09444d12488c0510f4090999269322458b24751a08da3312e46523c8c825118c49231014461024 12 4095 5 31 11 2047 23 8388607
def cc_11_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03e07827faf05e03c0780f01e0344642c05802e15c0a8940a80500a0140280484330508a00c410401000 0x93a4b24e12096cd765ab5a968d5a59b55960d5257b4e95cd36413458b0d0a56a5e95897654a5c95096a53a5694c95652a5494894a51a469049165123e8b08f58c12d9424a64f92550c484ca82d93c0a64d82523c08645a5492e5724b15092a1724a05091c8d24825492095247350916d3241a389104a243824916d3a4534291293a432429068fa2ea3d9024f55a9357864a5b592143c0b4e682500693241b540069313d2344f2d1240a54 11 2047 5 31 10 1023 22 4194303
def cc_11_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08458218208207e24ba4624224013c23c03c03062e12c12822422402401c41a11a01621221010e1026020020001 0x26035897ed413db4097c0f25e8302261325d358972d4265b5e994d6a64b56988d4a5134e8bcd3661a5d98495657a4a95c926422468bc906422369468d5e21496d85056493d9824e65e1355ae4c50f84d39c114b403d9760e65c0352f40c62eb548f29522ea548ca8d25524c906d123da5c96493a58a4d9208da41a3563a4b6501258ee8d23aa4495495232a488bad522da5426693655a4a954918992458b69522eb548b897099a4d2649162e25c9209523325c8e09514112855c4908802829809250354 12 4095 5 31 10 1023 22 4194303
def cc_11_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0025ad2808c246022050828014001e08f007803a09c04e007003801c003aa1c00e007003801c00e0070010a0800208100080001 0xa02d3e7fb4b9f2d1e7a3439e693e7824e9aa9366123f9668ee5823a9188de42a368f08ce7694f9d052e739479cc50de813f78a4edc61376da4cd9d92f6704b57712b57449d5892553448e7284f9c812e6f8479bc10d1003f3f80eceb83737a0ccd082f3140acaf82728608c7881f18c06c460170c604e6e25c9ac9326d25c9ac95001a549ac9189924526495001a349aed7668b5a9b6d5a6cb559b097a6ba5d9aa9726a24e94892a69a468c090a6923e9a28f59312d9a04a667925514484cc82d99c0a666825256086472349904e26393498c0e2628349208d15b234 13 8191 6 63 10 1023 22 4194303
def cc_11_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45229148a449633188c445bed86c3615ca8509f4f0783c1e0aa49198c05228140a05005 0x27f25c9fa5727e1509f61727d0509108d24393490c9122ea389148d27c1389ee4d27b0389ea0d09934e266d3645a3d9e48d55c93d9e24d55a0145729313f240566492778489dc1127614c9d6512089349d406274814808971592344fc4f15c1344aa0d271b5c9c4d412525c9c257270150 9 511 3 7 10 1023 22 4194303
def cc_11_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05f02f811998a0c5022811408a03f19f02f80761b909c80e407203901c80cc6640b105880c405c1ac09582a81093010c080001 0x1498d7a929aed093559a26a52d4d2a479a3524256a124ab48c952911274a824aa4248d1ac90a9011f4d123d67a27aaf44d597096d1f129a3c24aa44484ce816d1d029a3804a4d80862da2a47035491c4694644e28c09a517038a2c06922c9322d9ae513238a004691c11427f12e51023891446943c4e28709a50d038a1806800cd700192e27c454a100b141c151490aa2bc13421a8a84ec15284a2f4d245da346bb328d66499aad15351a2869b448d26889a2d0b341a144bd360976851274f324d9e04994249266d9214d92419684752348da830aeae11595962ab414546178a6c1a14980628afe05059e096abb125a080ba610164b602ad030514da09a97812524822a3c0419164991749024491a500234 13 8191 6 63 11 2047 23 8388607
def cc_11_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d14602205100860c3021810c08604301f0af807c03a11d00e41700b801c00d436a03501a023671610a044820c60408200082001 0xa408bd35d176a61aed4b359a946ab514d464c9a6d44349a8668b310d069312d525259a144ad3cc9567812a4d7251a1448d490916180aec1b15980a2aafe4545668a6d42149a8228ab7c5053702ea5f0594960aa8f4144b9026d40049a7e08a6081064592a53d2449e44894e48d29c09c537134a6c0714d40d15c92a42d244a660914c8112789223ea1344d64894b4522960a2232034a7869f4ecd2e9d1a3d343439e648f3c091a91922cc323f96c4772448de3d119d3114fa602974bc51e970a1bd113f78c276e384ddb7099b3e12f5de256afc49d4e091d2b04fa540974a411e94021a2103f3fa0767640dcdf0199a202f31605658009ca28118f201f19003623405c32009cd62549b84893689526b1264d624e26649b1748ea4811b27e12d57c24b1948e09992e28b13c 13 8191 6 63 11 2047 23 8388607
def cc_11_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xa02ce0a5092809404a025011458a0430a1810c08604301f0af026c310987043801c00e007003801c008183821420808208082001 0x35e23cac025157c492ac0145510247466a10785620f124b91241a9029b438516ad91c55a234ab22715604d0e281a54724da1a48a6c48f2aa094553124aa4051544090f29a82610584c2492770906a30a6d0c14583a092fec106b8a2ed6f45aaea8ad5cd156b91af57135dae069d5bcd36a292ed0b25598847b5b88eab691cd6c238ad646d5a88d6b311a4602318382b2fe8545e909ed6313aac42735844e2af09b55d135ab8268d6c4c53002ca3e05144407b55c0eaab01cd55038aa006d53c0d6a701a1b00318cc8a94f49122e1aa539234a922715204d2a381c5460348cc6b91711427912228c15c4fa8a13c49509802e10e450 13 8191 6 63 11 2047 23 8388607
def cc_11_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x8418027c27c07c07c07c05165004e14e04a24a04624604413a53433022461e31e01e01e00e80e00e0045040002000000 0xcd7099a284fe2442664b91c0952bf22f57045dafe6bd5c8d76bf9a757e349aea6855ccd06be92eca82599264ab5f0946a5126d11245af62baee4565ce8aad7a151af20ba7cc164f082ad78051aec6b95d0d72b411a003354ad246800cd124711a565138ac026956c0e2aa01a5103548b84b84c895255926d10245ad24b91948f2b209455f124ab405154c090991aa53925c9144a95a4d36b41a2d6724d91448b07c525fe0a0a6204947e0835948e2b211a383134ab20715480d2a4926d0f245 12 4095 5 31 11 2047 23 8388607
def cc_11_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8828428408408408405965615415404864233e23e03e03e038338036103a001 0x23312e1322542648a94f4972c4a2f57145db186b562cd66bf9ab571351afe68d628d16a612ed1425593249b64c926c9122ca424174a29b644526c80a2bb51413ce09b63c126c70229f1041aec6895d0d523291c48e2346bc270e0c4d0d881c1c5034a266a84cc9722d92a13335ca004a8e64d62c281e5840303be6b163117ac5a2ed7e455ade8a5628d5abf1aad8934eade69b52c9768912acca23db1047361c8d635918c201597fa2a2f604f6c309cd831356c426298c16520028a2803db040736040d4db81880335c 12 4095 5 31 11 2047 23 8388607
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_11_44 (Nat.sub p 1408)) (cc_11_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_11_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_11_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_11_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_11_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_11_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_11_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_11_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_11_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_11_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_11_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_11_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_11_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_11_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_11_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_11_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_11_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_11_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_11_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_11_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_11_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_11_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_11_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_11_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_11_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_11_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_11_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_11_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_11_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_11_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_11_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_11_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_11_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_11_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_11_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_11_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_11_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_11_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_11_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_11_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_11_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_11_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_11_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xb1c926c7245b1c526c7145b1c126c7045002d3ec0c5eb03176c0b56b02d3ac0a39b028d6c0939b080f2c2030b024d6c0839b020d400b4baf0d3abc349af0976bc251af0576bc151af0176bc051002d1ebb35ca9d15aba35ca9d156a735ea9cd76a734ea9cd36a723aa9c8e6a7238a9c8daa7235aced36b3b45ace936a7234ac88e2b2234a9c4eaa7139a9c4e2af928abe492a7136a9c4d6a7134ab08e2ac234ab04e2ac134a9c0eaa7039a9c0e2a8928aa2492a8828aa2092a7036a9c0d6a7034002d0e9fb5da7ed669fb55a8c4e2a3134a8c0e2a3034a7ed469fb49a7ed169f949a7e5169f849a7e11400a4fa7a9129434fa50d2e94347a6a8d29a938a6a4d29a838a6a0d294343a6412299044a5053e9414ba5051e94143a5852296144a5013e9404ba5011e940430029368e35ea38d768e256a389528e24ea3891a8e23ea384a68e125a380a68e02500292e81b5da2c4e28b134a2c0e28b034a06d4681b4da268e281b49a06d1686238a184e286134a180e286034a06d0681a4ea0692683858a0e1528195da065468185da0614400a479bcd3e802349bcd2e7d25c9f45727d1509f41727d0509bcd1e7a9389ea4d27a8389ea0d26f3439bc93e78a359e24d66f24e9dc122770449bc53e7494c9d2512748189d20526f14b9bc51e6f1439bc13e6f04b9c0d72703509c0572701509bc11e6f0430029166e25c99ad5a6d25c99ad5666a5e99a9766b24699a97266a4e99a91a66a3e99a8f66692999a4966682999a09400a43970d7a5c35a970d5a6293898a4d26283898a0d25c3529709765c2559704e65eb5897ad425e83c97a0c25c1359700e65cb58972d425c0350028fe4db5d936d6a4db56936d5658a4e9629364db54936d3a4db4d93697a4da5d95492a552469369724da5a93695a4da559369524da5293691a4da3e9364a6503549364964d8299384b24e12093609400a3b8fb17a3ec5a9285724a1509281724a0508fb15a3ec528fa976482548fa96a473508fa95a3ea5590cd3a4334290c93a4392890e092432428fa9523ea3e906d523ea399029523e94d8fa5063e84d8fa10400a378f69521a35d8f29721a3558ee9321a3468ea9321a34586897a1a25d868972362548d84a2361248d80a23602486896a1a2568689563423686895230a5c8c28f2309288c2492308288c20921a25286893a1a24d8b6d522da5c8b69521a23e8b29521a23d8ac9722b2548684aa1a1298a0936282458a08f6282358684a22695c89a5521a12686849624a4d8929161a124888972222548884a2221248680aa1a029880936202458680a21d95c8765521d8188760521a0268680961aa4d86a9161aa3d86a8d61a0240028ce11349844d161125d8449561124985a9321124584412a1104985093614245844122110468441161194d8465161104400253e06c5983ad120ea4483a11206c5181ad7606b5581a97a0c05481a9760695681a53a06946826d520693e8229520693681a4ba0681981a0540094b7fed76048388120d1ffb517fe975ffa517fe9360224c7fe915ff94e7fe525ff85d7fe144009477b7165fdb447f6111edc517b6d75edb557ee571eda567ea571eda557b6579f90547b6575ed94e7b6519ed93e7b64f5f62457b64f1f525c7b64d9ed9357c0d25f30347c0d05f20447c0935f10447c0535f01457b64d1ed92e7b64b5ed8197b605400943790d79e435a790d59e9a387a68d1e98387a60d1e4352790975e425579ad51e6a5c79a951e4239796951e42357900e5e40350024fdd4b5d752d55d4b4d786d51d4b45782531d4a5a752959d4a4e752935dd848776111d495e752569d495676c4f1db134752549d494675ed51d7a5c75e951d782875e091d493e75a951d49367524b9d48197520540093b74c121d30446e1179b845a746d71b84597428d5b845873c171cf0506e1159cda387368d1b8452730d71cc2346e1145c8a3a7228d9c8a357228d1c91247224d9b845071f161b825d71b141b8255714d61c53506e0935c3a5c70e951b824170b141b815a706d41b81566e04f9b81396fb161bf1246fb141b804e6e0135bc94d6f2515b804c6eb161bb2346eb141b80426e0105b8a4d6e2915b80400024dda035d680d55a034d6d6d51a03456d2531a02466ce531a0245680579b18186c6051a015a680559ae13c6b84d1ae12c6b8061ae014680549a014e680535ab3546ac971ab2546804f9aa2546804d9a012e6804b5a001a680065a5a4d696915a593a6964d9a0018680059a0015682935a0a456828f5a22446828d5a093d6824d5a00140024cd78b5d5e2d6978b565e2d559ca4e67293578b545e297978a5d6689299a2465e297197a4c65e9119782865e09178a5a5e295978a555e295193a4c64e9119382864e09178a525e293991354644971912545e29358fa4d63e91578a4c632d518ca5c6329518c82863209178a4a62e95178a46626d5189a5c62695178a4561a93586a4a61a91986a4561a91178a44610971842546100a1840245e290980b5460297180a54602931812446029117882a5e20a57ea4d5fa915788285ecd517b15c5ec5517b14c5ee9117b1445e2099788255e4935792455e20900092f5a2d7568b555a29297604c5a291974a445d209168a3e5a28f56895e5c4531711445c4061710145a2569689565a25496894e5a25296dc585b7141689465b00616c0145a2509689365a24b96985c5a6151688195a20540092b59c1216704453ed794fb5a53ed594fb5253ed394fb4a589161624505881316204053ed19608285820914fb4253e9755f25453e9695e25053e9594fa55564939592425648e95b3405648d95a0345645395914253e9515825453e52955a40556551560445561314f94654a9515414454a5115314454a0514f92e53e4a54f83d5401315004453e0c40092753a5513935d536571393555324f13923652e4f1392354e45793915d4e4571491544e4569391564e4555471254e45514595c5164f1391524e45394395c50e5513914a4e45194015c5005514012c500061400144e45093cb544f29713ca544f29313d2444f29113913e4ee5513913d4e44b93912d4e40653901500248d32b494cad1532a5d4ca95532a494d693132a454ca565341344ca545329494ca5140084f4a316530b444c251128c514a2d7528b554a25792895d4a21592c9384b24d12884e4a21192883e4aa951288364a20b9288264a20780084b484d7521351484975212514849352524c4849152115d4845452114948a4d1211414841392104900211d16c5947ed1116c5145ad7516b55476171169564721711695545a1791685d45a1391684645a0f91925c45a0d91682e45a0991681e45a074008433fed79149384524d0ffb5a3fed5911a384468d1119384464d0ffb523fe974ffa553fe9350f2543fe9150d3544349710d2543fe8e50c2543fe8d4ff94d42a100ff9453fe4e8ff939418935062454188f5072444188d5061353fe4e0ff93640f1610423440f140ff935400d2502124400d050014d4005150003e3fe4d00083f3d2d74f4b553d2568f49563f24d0f494e3d2534f485e3e80b0fa0243d2168f48563d2148f48463dc970f72543d20f8f48363d20b8f48263d20780083b381178e045a3cad70e04593c68d4e0458381158e04523bed70e04513b88d4ee036381140ed458380974ec450380954eab583aad40e024d3a0970e82543a04a0e8124380904e023d39a950e0235380534e01413804f4e013538f140e005a388d40e2250380158e10243800f8e00390020dcd235d348d54de04c348518dd04c348514d205e348168d20563620f0d88343620b0d8824362070d2052348138d204d356d50d5a5c356950d203e352950d20363480b8d2026348078d201d0020ccc6b5d31ad54c6a5e31a974c6a5c31a968c6a5631a954c6a5431a948c6a4e32c970cb25431a928c6a46320970c82543204a0c812431a908c692931a4940082f2ecd74bb3552ec528bb1462ec4f8bb13d2ec178bb05a2ec158bb0523004e0c01342ec138bb04a2f9160be4502ec118bb0422ec0d8bb02e2ec098bb01e0020acb99482e6510a435e290d68b6b5c2dad40b695c2da540a4356290d48b49382d24d0a434e290d28b1c582c7140b194c2c6500a4346290d08a425d290954a413e2b8970ae2542904f4aaa4d2aa914ac2442aa534aa9452aa058a413c2904c8a41312a0934a82452904c0a713c290128a5a402960b0a40462900b8a402900209ca30541e8d74a205c1e8d54a103c1e84d8a003c1e84d47a05e1e81747a05c26e1509b84c26e1109b82c26e0907a05a1e81587a055264934992451e81509605c258130960442580b0960241e81487a04e250170940541e813492a4d24a9147a04c23e1708f85423e1108f82c23e0907a04a1e81188d85c2361507a04522e9348ba4522e0987a044220170880542201308802c2200908801c1e810886a5c21a9507a03e1e80f47a02e20c1708305420c130830441e80b48124d204914810261e80b07a0261f81707e0541f81307e0441e80947ca4d1f29147a0241e80787a8441ea0b07a01d00208c65b5d196d5465a3a1de95065a361965786595a1965587493c1d24d0659521965387195c1c65507193c1c64d06594a196518659421b4d506d25c1b49506d24c1b69106d2441964f86593a1ae950659361a85706a1541964c86585a1a25706585619e4d06584e1961086583a1960d80081f19215047b5d18e17047b5511e92847a46180d50612441809106012411e8f847a3211e5285e13411e5184792e11e4b44785e11e1745b24511e1704785a11e158478551569345593a1564d85583a15a090558361560784785411e1484784e14c1705305411e12847846140170500541400f05003411e1084ea5c13a9504783e1341704d05411e0e84bb5c12ed5047836124170490541241304904411e0c84782611e0780081b0ccd74333551161103325e0cc96843b5c10ed40332560cc948421340cc9383324a0ff1603fc500fe130332460cc9083c25c0f09503c24c0f09103c0240cc8f83323a0ea4f0332360e4570391540cc8c83812c0cc4e836a540da4c0331360d60b03304a0d2500330460cc0783301900205c0135d004d540124a0c2530012460b4d502f2440b49102d1240b69102d0240048f801232004568011560a84d02a034004538011420044e82813c0044d82702c0044982602c004494250480041782384c08e1100105a0041582084c0821102083c0820d00105207e4e00104e0041341ca4d0729141c93a0724d80104c06e1100104a0631601a234063140188400620c00104600411410b4905a8d010b4104293410a450421281084604e0901083e0420c81082a0460b0108260420580104403c1300f01c0041080cb540329700ca540320a00103e02c1300b0440040e809a540264c00103601a1700685401a1300684401a0b0010320040b80102d010170040540040780195400a110018440060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 1428 bds_11 (dagTraceF m_11 s_11 7 f_11) (cur_11 0) s_11 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 64 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_2 : treeBlockF 64 96 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_3 : treeBlockF 96 128 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_4 : treeBlockF 128 160 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_5 : treeBlockF 160 192 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_6 : treeBlockF 192 224 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_7 : treeBlockF 224 256 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_8 : treeBlockF 256 288 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_9 : treeBlockF 288 320 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_10 : treeBlockF 320 352 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_11 : treeBlockF 352 384 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_12 : treeBlockF 384 416 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_13 : treeBlockF 416 448 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_14 : treeBlockF 448 480 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_15 : treeBlockF 480 512 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_16 : treeBlockF 512 544 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_17 : treeBlockF 544 576 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_18 : treeBlockF 576 608 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_19 : treeBlockF 608 640 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_20 : treeBlockF 640 672 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_21 : treeBlockF 672 704 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_22 : treeBlockF 704 736 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_23 : treeBlockF 736 768 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_24 : treeBlockF 768 800 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_25 : treeBlockF 800 832 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_26 : treeBlockF 832 864 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_27 : treeBlockF 864 896 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_28 : treeBlockF 896 928 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_29 : treeBlockF 928 960 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_30 : treeBlockF 960 992 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_44 : treeBlockF 1408 1428 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nj_11_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_1 (fun _ h1 h2 => treeBlockF_at nb_11_2 h1 h2)
theorem nj_11_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_2 (fun _ h1 h2 => treeBlockF_at nb_11_3 h1 h2)
theorem nj_11_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_3 (fun _ h1 h2 => treeBlockF_at nb_11_4 h1 h2)
theorem nj_11_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_4 (fun _ h1 h2 => treeBlockF_at nb_11_5 h1 h2)
theorem nj_11_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_5 (fun _ h1 h2 => treeBlockF_at nb_11_6 h1 h2)
theorem nj_11_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_6 (fun _ h1 h2 => treeBlockF_at nb_11_7 h1 h2)
theorem nj_11_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_7 (fun _ h1 h2 => treeBlockF_at nb_11_8 h1 h2)
theorem nj_11_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_8 (fun _ h1 h2 => treeBlockF_at nb_11_9 h1 h2)
theorem nj_11_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_9 (fun _ h1 h2 => treeBlockF_at nb_11_10 h1 h2)
theorem nj_11_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_10 (fun _ h1 h2 => treeBlockF_at nb_11_11 h1 h2)
theorem nj_11_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_11 (fun _ h1 h2 => treeBlockF_at nb_11_12 h1 h2)
theorem nj_11_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_12 (fun _ h1 h2 => treeBlockF_at nb_11_13 h1 h2)
theorem nj_11_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_13 (fun _ h1 h2 => treeBlockF_at nb_11_14 h1 h2)
theorem nj_11_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_14 (fun _ h1 h2 => treeBlockF_at nb_11_15 h1 h2)
theorem nj_11_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_15 (fun _ h1 h2 => treeBlockF_at nb_11_16 h1 h2)
theorem nj_11_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_16 (fun _ h1 h2 => treeBlockF_at nb_11_17 h1 h2)
theorem nj_11_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_17 (fun _ h1 h2 => treeBlockF_at nb_11_18 h1 h2)
theorem nj_11_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_18 (fun _ h1 h2 => treeBlockF_at nb_11_19 h1 h2)
theorem nj_11_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_19 (fun _ h1 h2 => treeBlockF_at nb_11_20 h1 h2)
theorem nj_11_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_20 (fun _ h1 h2 => treeBlockF_at nb_11_21 h1 h2)
theorem nj_11_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_21 (fun _ h1 h2 => treeBlockF_at nb_11_22 h1 h2)
theorem nj_11_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_22 (fun _ h1 h2 => treeBlockF_at nb_11_23 h1 h2)
theorem nj_11_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_23 (fun _ h1 h2 => treeBlockF_at nb_11_24 h1 h2)
theorem nj_11_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_24 (fun _ h1 h2 => treeBlockF_at nb_11_25 h1 h2)
theorem nj_11_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_25 (fun _ h1 h2 => treeBlockF_at nb_11_26 h1 h2)
theorem nj_11_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_26 (fun _ h1 h2 => treeBlockF_at nb_11_27 h1 h2)
theorem nj_11_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_27 (fun _ h1 h2 => treeBlockF_at nb_11_28 h1 h2)
theorem nj_11_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_28 (fun _ h1 h2 => treeBlockF_at nb_11_29 h1 h2)
theorem nj_11_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_29 (fun _ h1 h2 => treeBlockF_at nb_11_30 h1 h2)
theorem nj_11_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_30 (fun _ h1 h2 => treeBlockF_at nb_11_31 h1 h2)
theorem nj_11_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_31 (fun _ h1 h2 => treeBlockF_at nb_11_32 h1 h2)
theorem nj_11_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_32 (fun _ h1 h2 => treeBlockF_at nb_11_33 h1 h2)
theorem nj_11_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_33 (fun _ h1 h2 => treeBlockF_at nb_11_34 h1 h2)
theorem nj_11_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_34 (fun _ h1 h2 => treeBlockF_at nb_11_35 h1 h2)
theorem nj_11_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_35 (fun _ h1 h2 => treeBlockF_at nb_11_36 h1 h2)
theorem nj_11_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_36 (fun _ h1 h2 => treeBlockF_at nb_11_37 h1 h2)
theorem nj_11_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_37 (fun _ h1 h2 => treeBlockF_at nb_11_38 h1 h2)
theorem nj_11_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_38 (fun _ h1 h2 => treeBlockF_at nb_11_39 h1 h2)
theorem nj_11_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_39 (fun _ h1 h2 => treeBlockF_at nb_11_40 h1 h2)
theorem nj_11_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_40 (fun _ h1 h2 => treeBlockF_at nb_11_41 h1 h2)
theorem nj_11_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_41 (fun _ h1 h2 => treeBlockF_at nb_11_42 h1 h2)
theorem nj_11_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_42 (fun _ h1 h2 => treeBlockF_at nb_11_43 h1 h2)
theorem nj_11_44 : ∀ i, 0 ≤ i → i < 1428 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_43 (fun _ h1 h2 => treeBlockF_at nb_11_44 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 1428 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1428 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := nj_11_44
theorem lb_11 : LowerBin m_11 s_11 g_11 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f0f0f00f0f0f0f
def s_12 : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def g_12 : Nat := 0x10101030030f070f
def ep_12 : Nat := 0x200000040000000020000c0008000000000000000010101030030002001010100000000400
theorem epk_12 : ep_12 = edgePack 0xf0f0f0f00f0f0f0f g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f0f0f00f0f0f0f &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540aa0520e901480a4052029013459a04d026813019804c0260130098047163811818c04602205100860a9680d0001 0x1c4580368a00685000c02e01705402c0780540d00a01601013001c0b80341500602600b04401405800c0900302e0050540060280e09681b12b03324e0644840c08f81711900712d0042540b04981489282705e04a0b40901580f82901e04e03a0940641180982101203e02207403c0d80481900802e00e05a0100780100ecee34f9ba69733cd1e521a1c9524f90c4971c491e2d121c4723f84447701c8ddf5919be114f79c296f0c51dd28a1b8613f6e4276d3c4dd98899b1812f5fa256b6449d4e891a7d04f4ce09693011d1a821a1e03f40a0767400dccc01998102f2ba0564dc09c6c0118b901f0fe0360e405c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03a0330e41bc68f900a003c2780f01a2302600b096024448080900200308600a11402044008010020040004 0x1e04c7a4d1e1207c8c1d85c060b3da5ef496baa56e894b8a4ee092b5246d290b423ece8eb2a39c88e31236be8caea31b08c2a95ea054a694a8e51a213a804d9d12e084b5f82e100b5f81e7406560125204540246e171aa38680d0d024620917a5420091682c568c1502c50521302c461311044420f10034 11 2047 5 31 10 1023 18 262143
def cc_12_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c21284201801f15695054132485204451038ce0380c22c4b02c0a12446318060108401003104801 0xf88f2f09e5a124b42895893aa1214f23a9046d70536d8a2c612db224af80a55810d7148ac2414c492989054230a4269444b279184e12c922412849249a04c450962812048231184512c842890c4c208900302c 10 1023 4 15 11 2047 19 524287
def cc_12_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0bbb1b0b0b0b094909090828080808080805d5149484841404032302905 0x3f1247d244f82895c493c9ae78350ee4b9d8943991c72234de8b1b914369266c240d62992c493311e6613cbc4798c4f2109246238824698457300aa43124 8 255 3 7 11 2047 19 524287
def cc_12_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f07e068ac8590310e20c0380300600b85686d05a0b4168282d00a01402614a1941282504a080af09e001e 0x13c512a12553a46a62954851a849f501329f25d3a48a700e9d815050a8ae090182e0305c940b926151aca64805c8f0a91c0f2341a258248a0b9121518c9e4305c850a9081320c22218245e470cc8c2e12d5ba56b549d6890acd1f58a32b025d5e4b4e89281122aa0bd521766c2e4d05a990ad301565c2a4b0529509d2412a4423460428b07d100ea1c1b410328104c74096000f0101d 11 2047 5 31 10 1023 19 524287
def cc_12_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03e03c0780e85069e13826c2c0d612824c280cf09a2340604c016118a208400610c01802084004200400000 0x812cbc2b9765535d2f6aa52d4495a491b451d68236cf2bd9c56b34ab65152c729d8452b04a360142bf27d7c4eaf49b5d1328025c0e4b6c015578293f04c0e084fc0b40815a60b8a2091f02e5584ca20996c8e2842e35834a00b89c0927c2e318249e09964952742e228242d02938170a81256134ac2695c922b52253158ab2a8f8510142a1d824a52694a4d28c9a51128 11 2047 5 31 10 1023 19 524287
def cc_12_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204006000f047803b04acc50128012088824401e10e046823401a00c0460030012189004801830c006003001800228100080001 0x531406f125374919b8252591210180a4d8d6a686ad3134e981a14bc8e65a462ec13d6c89d4ac4da5026b2605e9282ec88172380b51b0568d02ac64152260a51204e87826c38132100950504681022bd8111de084ee03e7601ebac0b9cc05ae502c41015390099be04adb02404811368079b203a371446b09a09849028248d34501a0a602849062278261506609e32c4d050258c92386411a0504e18c2b8c51546209e30c4d0342580a128 13 8191 6 63 11 2047 21 2097151
def cc_12_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8787c1e0f0747a1c1a45028140a050280e67038184c06030180c03a9c0a45028140a005 0x7f1287d1447c12080a4a7fa467ea3e7e2327d9297c9217682d7b8257a85c7a0547984c7903c7882c7802476844018347505c748547404c7384421824332306e1387185c710547084c700440502c 9 511 4 15 10 1023 20 1048575
def cc_12_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c461eaf066b2190c86432190a550281407d3c1e0f0783c1e0aa50280ec7038070201001 0x908549004c8f8448f02c8e8248c05c8804c818447482c710248c05c8b84c8b0448a82c8a0248885c88054858447402c708248685c86054858448502c8482483a407ea3c832308205c818547984c7683c7382c7002480140 9 511 3 7 10 1023 20 1048575
def cc_12_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808808808047e17e07a247a4033c23443213202c32822422211c31c01a11811801231200e2045040040002000000000 0x9ea3a9e2369c829950210193c9ca300183cacb5eac35aa9b56a9352a7b4ea734aa4346a3b42a2a4aa1a469c23e6d23da113ea093da013c5f139311359f9329f1319d9309d03e7703d9d02e9c029958229402180844938346f02480034298249aa509184c7f8346e8247f03499a387e8449903483044838347d8446e0347d034972547c844330249603c7c034952307b8449483c91a5493a48908548884c820447502c718249224a91a46 12 4095 5 31 10 1023 20 1048575
def cc_12_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0cb69602c058098d302604c0981301e43c0780f01a2340680d01a0340680828e11c02885006208210020002 0x2300b9210547982642c1101405843024c01ad5f8d5af869d7b342bd11cde08c6ee27d7613d9c09ab644cae60bd7005ab782b5b814ada09d6c04ab382358810ac206d38035b00172200aabe04c11022af00f364076b84895b148ad0a255cd72ac6a15515caa0a85444e2a02694d458a622852c9329429949140a211a5188f27a261442409e0900404f2724786313c 11 2047 5 31 11 2047 21 2097151
def cc_12_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xcac8bab1a9a8a1999190907b78786a686868686868686845404040401d0a0801 0x5fc942b80b97d238a581a5180d0bc04979254960124a40d2b848975148ba0a25c80b2e20496b458b522852c932d229968140b302e594152880696402cb181218c4f0202605e238 8 255 3 7 11 2047 21 2097151
def cc_12_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x98047163811c08e045092c0901460a3011808c046021090808403c19e00f006c33601b00d806c02c29600b005802c00058000000 0xd085cd0054cf83ccf0340a02ccd05401814db14dcc94ae7146e6145e585ee505de485ce185ae1056e0855df854dc052db84edb04dda83ed903dd883cb103ad8036d6835d503477832d482ed202dd182c4602ad1026ce825ce02409822cd81ecc81d792349924cc995cc915093a3cc8128c792479238c6938c6134c525cc4a5483a3cc4128c3924cbb4acb346caa5eca25ac8a56c7252c5a4ec324ac2a46c2242af23e7623d3412dc1929c11255d121bb83abb0399d036760319d026b0825 13 8191 6 63 10 1023 20 1048575
def cc_12_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0d0d0d0a6a0929090906d686868683e38382a2828282828050000000000 0x37cb9bd3cde1a6ecb37449b91c01a26b0d368b9b354a21a698b33e49af5cd72a6b131e479a52ccf126b0f7566ba85cd3aa698f34a684b24 8 255 3 7 7 127 17 131071
def cc_12_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x86043021810c08603e15f00f807c03d05e80f01760ba04b4858028114009044801a28d006803401a00d006802051000218100002 0x1dd458771141db24c7689006b14c759141d435000c9300304c801179ff45a7f5165fc4587dd159f64527d1145f2450744d399b34d7bc939ee24d7b493186249520915ea2427a4905e82407988f5e5235780539df14d778530c21491a8515d9142760505d7140754169d3056748139b704d7480f9d10397380c9cc031700151cf04c734131ab034720151b403c6bc0d1a802c684091c805471c0f1c60347140b1c40246f8171b303c6b80d1a702c6800919a01c6680e9c0036 13 8191 6 63 11 2047 22 4194303
def cc_12_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa047631188c46230f5713817ab8552a150854020100802e9287438188a45028140a00a00 0xff1ae7c4973d84a1e415cee8a87d5173f64b9fa250fc8ae7e0543ac0b1d4034fa9ae7c0973d64a1e315cee0a87580ebe606df1458f822841c933c4299db140f622c7ad14296499e114ced0a079cd3216489e723d7e11af9c90216681e4458f1a28068933c4299e1140 9 511 3 7 11 2047 21 2097151
def cc_12_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6da0740661c8390320640c81696d05a0ac5582b04a6941282504628c1182304226cc2d8500a014028002800 0x23435e8ccd6a303568acd4a0634e6d8d362a24d8a49154f23d8908e6232356108c47113d8884e61f1353004c61b04a868125d20466d8105d203683c0d5b901473c0d1cd0448649221824485c522161446e41221402c84c091f54587f91414b24c41c9006b14c0685020d13c8304c2092388208c1be05c720150f203c5100d01402c12c0921d15a87055a1b14e868535d114566450a1505e84816a1105684014a0f0467441160e03e5b00ea0b0364200ca0a02e2480aa0702607408a0601e664075fe45c8109220324480852201144 11 2047 5 31 11 2047 22 4194303
def cc_12_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa87502a0540a05402804c29427d8f01e03c0780d11a0340680d01051c2380700e01c03802284008010020002 0x1fe4509005323f1408f04f23b1300980b05702400c0524a4599211464215d8d856a461569105564305e9081764104e84012a3e0466e010a3d03e5b80ea3a03644c0ca3902e2580aa3802607c08a3701e8d80763215c8c45422f2388b88d22d1388b04d1d40343ccd122825c89c950f324c8984a22512488516220450 11 2047 5 31 11 2047 22 4194303
def cc_12_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0190b20640c8178ef05e0bc160eb0d60a8350290d01a01308ae140242480710e01823005082400200000000 0x7211425e1504849525b1289684912145095c542560500151500515c9444d00335c00c1724e02c93517a3745d998d76333597dcd566135197cd365d3459709759425954c9565925196093655245950574ce1591d4556531519485265014193c17a4305d93c13a4d04991810a440418700e9d303692c112491447f81124705c91417127248570910281481f051003054 11 2047 5 31 11 2047 22 4194303
def cc_12_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb023689a04cc1601af05684b40580ab05580ac05602909480a40500a801208900460a3011801dc0e007003801c00e00118080001 0xa04d38a4342a004f67f1359a117a4245da70d769a355800d3699349a60d162b341a5c976952555649369424aa4c92691248a4091a8f245a389118e241a345668b1511ec5368814aa1c52686148a0c51a821459f8510ca1419e416a7805993c15a4205193c11a770457d41127002c9bc0727b1449801126e02c91c112450549b40b1b90387d51624e05415c0926f0349c0d266e3419b41364e0450980b27c4599e91467915e9e05764d1558d854a1d14a75451a770569341567604e84812a7504670c10a7403e5c00ea730364700ca7202e9c40b66c02c2680aa6b0269a80966902409408a6801e8d8075c83549948e26423498c4e2621347500d26045c 13 8191 6 63 11 2047 22 4194303
def cc_12_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8412088f827c03a11c04e00682320960c9864422200f086063001800b0458024212009003061800c006003000c30210100080001 0x1984c010120b60d2ad7346b5497ad3252b4892acf246a8c8f6a023ab348dacb235b2857ac915db20572c615ab0c55ac2155adc552b3152ac053aac14aaac51aa6142a944faa313da884baa012d5e00e52d0312c40a42e0212e80769f019a78054090116f91524b45ca6c541be35c4611528015427851292248a585427f1445709128a148a14512923544609712424da489152735ca244e284134a0495006154a304d28a248a249107c1440a0d7285138a104d006450a045209e340 13 8191 6 63 11 2047 22 4194303
def cc_12_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x801f17c1f0785e07810e40100400d3340d02c8b02c0b020c80200802008011040100220802000800 0xaf892576d02c147560236afca757a50abc2755d136a9096d424aab924d5c1255e414a5c084b203217811ad8ae56a4f2b425959238ac49c55e572ae2a95692caa8ae552552a803153814a90aa0064d2a12a801924 10 1023 4 15 10 1023 21 2097151
def cc_12_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d0790f20e02e71a1321640b8960a63444805001a3340588b0122240404801001c23806086300600000000 0xb7c4f00313c00c4f043024be8d7af935abdcd5af6352bccd3af234abb4d1aec342bac96ae9256b708faa223db9c56ae4156b8053ade142b744faa513db744badc129b3448acb121b6c0f4880391880d6da03134007440015b04552b2134b00552bf154b58512be144b508d2c4154b14492bc154ac4492bb134b45142ba154b40532b9154b384f2b8154b304f2c7154b1c552be124b14542bf14cb10502b615ca904f2a112c 11 2047 5 31 11 2047 22 4194303
def cc_12_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82a7940280484901202213c4780f01a2302600c018030041080100200308600a1140280310600c010401000 0x5e138c58d2b15346c5096b13256c4493b10242c3c8fb0e23db708d6a0232c3457b0c15ac2c55b0a152c2453b0814ac1451b04142c0c4dadc135c084baa012d5e80e52f0313440b4440252f8076ff019bf805411011bf0122fb044be0572ea234b98492f5234bd04d2e3124bc5162f0450bbc132ee040ba8942e5144ba04f2e6250b94512e2144b8c8e2e1138 11 2047 5 31 11 2047 22 4194303
def cc_12_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85a8750662cc19056e2c0542a0530a41480808f09c1342604b09602824849012024030c508a00c418030003 0xc7c4d2e8124b7c4931c450bd05306312ccc0d6b2e356cb497b2a25aca495b28252c9c93b2424ac8c91b22242c088faa323dc8057b1e152c7452b1b146c3c4eb0e139b744daa3131b7449b031251a00b71a029c64094820212cc06430011c5c8d2f514cad0492d615cc488e2d0134ab4492ce124b304d2b4148b144b2ea134bd48d307458c19142ad140ac44b2b615cb1c5530105cc001500a02c 11 2047 5 31 11 2047 22 4194303
def cc_12_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0312de2b83686d05a0b03602c0580a467e8e09c0304584b0160244404708c11803003186008210001000 0x341279a0134cfc9667c0633d02959238bd51a006512ad25001924cd09c6664c01a241a6a5ed2d2967493736495a4246d1922e208eade46da295ed10ad68455b3c2a59d94ece8a6e724fb042759c136a989966e4bb3625a5a0290c810980077350339901504c08d6a8d32f2a19094cad5246589332b4897c15cb98925e84d3264b992a54b8c925648f3214a97c144 11 2047 5 31 10 1023 21 2097151
def cc_12_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190301600c01786d1581b01586a0ce3983302508fe1c030460082100200210400420801002000200000000 0xd791435d14cd684935b350d64d0355138d5849355340d5d1400324cd504a00314c12c0937145edc116b6e459db51636b456da114b66451d851435234ecdcd376024dc90926ed245d7c9075c15ad6055b5314ecec5375313ed484e748132d184c71b12eb3c48b5104d2481246a045d40104d201d11c0574e144d308d343124d291434914cd1c53343150 11 2047 5 31 11 2047 22 4194303
def cc_12_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b0722dc5b8360ec0d81b0331e60674c05803005c2b81702a2540a04f29e0344680c09802c20a800800 0x37d13cdf04d367458dbd142b1130dd8173750540500b38525ae1095b8224ee0493752245cd890b1d23eb488cb8015edfc56b7e156dec54b7a146d485177913ec204eb78136ab04cb7712ecd84b4d402d134094c201ddd0067730150740476f45cdbcd736745cdb05735a144da88e369234d7856359154d6c4d36735cd5c57363124d8c4936523ad908db5714ed2850b5e13ad884db1c12eb44488d301d130056f4134 11 2047 5 31 11 2047 22 4194303
def cc_12_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08e08458028007e17457407217207015ca5a15a05a05a05625415405214c34c04a10fe0c10a10a0062041021001 0x73e8e39e469ad934e741c7380d2f5469aa134b8892732973984a989138b849a5c649394249ca144e5926f2a9178e29dc6142e0c9d6a84db12255c99262d80c86a046b2499b6244e38947164938b251c6238d749a7144906b279d235ee85ad740d5b9b6a5bbb4ece9a6de68f79a475cba39e491c7228db9046bc7a34c8918f1a57b892a5c114ae04a4ea651b3a283a9936de89ae224aae024c3883de201cf0e0d48c0625a8190cc08e7e4934e2b9c1a38d249a68e5133f291a192c 12 4095 5 31 10 1023 21 2097151
def cc_12_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1460220510084142020050007e0bf01e06e437203901c02e007003801b82a4e52029013849424a003881800c00600108002000 0xefc573ae124ef4573ad13400c553af134dbd14343140ba84d2c5130c7c4b2d4120ebc572b513cea44b3b1034af8513b2349ec0d07af14dea452bae146eb45178a13ed304cb1f12eeb048a8c04d944114d601d148057a913400c4900605c0980b3c2459f01147ba25dea096bbe256ef09578924ed2c90b1e23eb4c8cbbb15eee8577b914edec52bb8146cf050bb713eed84f7b513cc284ebb4136ecc4d7ab134acc4cbaa12eea04b68b05d940154d502d140094ca01de9c067a601507c047a3238e888d36c15c 13 8191 6 63 11 2047 22 4194303
def cc_12_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a82a61a41a40a40a409e39c19a19a09629419409408e353e5205015004c24c04824614414214200bc081061003000 0xf7c913de044efc513bd154f648e3d8234cfc4e367458ad04a2b513cba84d005054f444e3d01300a0483e0459f75147dc25ef6c977c6255ea094b8524ad7091b1423ab9c8dbda156f18557d714edfc52bd6146d1050bd513ec304ebd4136b184cbd312eea04b68d05d948154b80290e0084ce01df48067cf0150940475b134b1c952e6124b1d142e512400cd700315c1f0553c645eea9177cd35de84d676b355f30d47cb25dca8966f7255f28947c924df20917c715eeec577c714ef18527be142ef05078413ad604db1312ab9049bc505d26816475055f10144b70190d8047b2134ec40936f144ec04d3c1044 12 4095 5 31 11 2047 22 4194303
def cc_12_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9429409409409409408a58628418408407c47a17a07a07a07a07a07434964804614414404023e13c13a13a003c001000 0x8002b8ffc541fe91e3fc1287f6248fe80a1fc8122b11385e826800c911fa92e3f425455a250b8c4900191a1072307dc258fb4481fb1a6bf234a80a68d00cd160112f40125a7fc4acfe0949fb9273f624d7e647cfc88f591096bf11297e024aa98484bd81c93003130805afbc0a5f60128ef0216d82b8ad9151f38a832112c56c4b8be05702b8123d345e7748badc4d35f51a4be9345736682fa0975f312aafa24d7ca492f9091594120bdc15a7b62b2f1c559dd0a8bc71467b428ae344f9a689932012e5aa2441ec135f1824be204512c08235c0742a80ab67144 12 4095 5 31 11 2047 23 8388607
def cc_12_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81903205c4b81702b1d60ac1582b0503a0130a50c8190120240480901201e305c0800841000100000000000 0x20f8ae41e15083a0b90701420b11a41a138832269058d420a9284141500064990484a0019262f52448180b902c1508582214403481405902409210a2f42045a8368ad06114a081a73f334d82e4b504c95a089273f724d82247d0408e60291940323181e29ac20525768a2c0e14162a252b5c4860682696c04929008b0201051481e9e503532c05a50c0960312640424c 11 2047 5 31 11 2047 23 8388607
def cc_12_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40d83d80cc3cc0cc0cc0c03c00c00c00c00b43b40b40b40b40a83a02a009c18c4881880022000000000 0x21f24a87a919fa2548764a21d1247ea97217928854491faa5c86a4a21a12486097217a545c64921595c8545515692c5648c18b93871650213a4a84c9198b9297264847903c88cd6a22356884d3a20b4d820d15f934288097a1fa5d8789721ca5a87095a1ba5586c95219a5286491a082458628f9f923d62c4e56c1316484b61712a85a4a61612885249a1412584a4915612132e0f4a283530c0b61202984609484021 12 4095 6 63 10 1023 22 4194303
def cc_12_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a44a40a407587407407407027007007007007006656226205a45815805805615411dc1821611031000c20a1062003 0x8c29363024a8be91a2f2458d6d7633b5a8ded5a36b558d897a35a5d8d493a19a4a8d2919fc2428d08fa33a3d6504b63312a8ca4a6321288c649a311258ba4915992131c0b62e0298b6094898218b04e22b93482c8d22a1388a64d2290388a20d2092345e84d221a3a8248d8be82926608558a3c1e6130a5a3c8b2d7a2b35a8aad5a28352862d39fb34d88492a20a49822919fb2418228da192355e64f62793a89c4e6269388984da259358944d182131454134f304529e0f6248398900d4b10312f80a4988217fa8d2139347164921ea4c88a5421312480c8d2219388089121ea547fa921fa2548604a215924 12 4095 5 31 10 1023 22 4194303
def cc_12_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c7063031808c045060890408203f09998c816010c9060028214008084001820c0060030010206083001800030000000000000 0x335c0064b8b151717c0ae3e725c65e478b1c5517509a2bb1348ec0691dcd263a9a0c4523a82846cf9c5355e8a2b2f12d75824aa581352b82297f02926a0425709512b0aa1210548fa8bd1a1176429aec563598366ab210d46419a4c7f3418fc4bd1b09763f12747d2498de4851b49062211d4132368f82bd1ec5763d0ae30c1595ee2ab1e454a3c0a8c741507cc29af2051597096ae91258e60ba5c0164a982ac7205152a09a954114bf0149340218e04b917c4923712e45e1240064a91844900191a4601245cc2491845723009e2b412c 13 8191 6 63 11 2047 23 8388607
def cc_12_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a039e19e09e09e098398065a6216015c25c05c05635605225015005005005004a317a1411020c20c00a1081004 0xfd51424f0ae49d15056c2b84601724c81649802491a8bd1ad176519acca035184269b27cd264e1a2c503419284b524c9663f12b46b2518fc48d248915f40aebc91555f429b26c5264d0a2b0a14152e0ba960154ac826c9704992c08a5b81063812246e2545f02b8b14541fe91c491138920268ad04a1730922b513c24e4612244b24409049435e9266bb1f4d56339a944634a82e68d24895a3e92ac8f24e87249523891a0092148d23e8ce47acc04f57589ab2a12d91825322c4956309098003926c0626500b645014c87025238042fd11520a9224162347e86b91dc5415d9204760409044711d45424089a480034 12 4095 5 31 11 2047 23 8388607
def cc_12_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004b165812c09604b0230b10280240020010008003b15d80ec07603b01d80ec06a3320d900c80620a9201cc0c00600300006000 0x97e4712f88d1ad89a4b3038958068cfc8f25d0944b91249640512ac091b79a83df1587be492d88906510a6c8114596a4712d08d25989c4b21343a80692a0970dc91e4ae12895a2492b00a2558121fe3504f60b0924142538204a834d94c68a9ec924f9920ca114d90028af78125e0820cc845d98c8b533515a6522acc935e9906bb31cd3a631a6ca025d8fe4ab1408f66291d4c42399864713088da6091acc02347f0462f74565e00a8b9b13d97a2752f04e65d89c4b813696e26b2d84d19e098a7a0594900a28ac0f65881d4b003995e0712a80da5481aca5034370062fd4d525109a4a1034 13 8191 6 63 11 2047 23 8388607
def cc_12_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa577a7417027007006e16e06e06a26a06a06246206012da2c02a12a02812232201e21e01c11250e20a2005000000000 0xfa9ac4e223c9c24613804f26f8984ed45e9d88bb36d156632294eb3569b66ab3a8d3a631a6ca325d9064ab1588f67391cce6235802462f80565e10a8ba113d9ca2733904d5a2098a7c0594940a28cc0f67181ccde03538606200cd70019ae4d31506868b934d171b60ae4d3349996682a6c1352f0229c80549b68bd31d1766e1af4c935d9b869d36cd26669a14ca3419b44bb0e49660d92acd92519b02bd35c5766b0ae37f1596d62ab35454a6a0a8cd21509a20ba848164fb82acd005153409a974116671ae4a70349986b932c5425301a00335495006800cd120b11a4bf1389742692d40e25701a4823547ea4b90f893641122bfd23c97c2512e44925a0144ad024 12 4095 5 31 11 2047 23 8388607
def cc_12_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x290520a4138a704e09c138241c803ac684c094210c200400230400800080000000000000 0x4f714c9ec2806f8172790164f10249d48bd321176769ad4ec3599b86ad320d466e1a34eb34584249b3e09267a922c332416e229b3d0526798a2b7b1415380ba97c15500026cf00499de08a840106671a24cc3546d82b8d0c541fe91c41623467e270d6c4d0dc81c1d40347e84a93a44a274092367358 11 2047 5 31 11 2047 23 8388607
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_12_39 (Nat.sub p 1248)) (cc_12_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_12_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_12_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_12_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_12_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_12_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_12_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_12_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_12_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_12_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_12_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_12_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_12_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_12_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_12_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_12_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_12_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_12_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_12_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_12_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_12_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_12_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_12_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_12_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_12_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_12_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_12_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_12_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_12_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_12_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_12_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_12_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_12_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_12_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_12_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_12_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_12_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_12_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0x277a499ec5327b1409de916779499de5167882c9e2092778499de11400b4f9bd17a6f45d9bcd5a6f34e9d04a2741249bc8e66f2359bc4e66f1359bc0e66fa3c9be8c26f93c9be4c26f035002d2e6834e9a0d266825d9a09466815e9a05766815c9a054a681519a6d26681509a017668051002d1e6735c94b15a65b5c99654252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d6529349648e2592349644e25913494a0ea5283994a0e255928956492558289560925283694a0d65334d94e1025334594a0d000b4392cd66509349420d24b35192cd264e95c93a5424b34592c5264b1459300b24c02492c1264b04500293e43b5e90ed7643a569204e24813490e93a43a4690e8fa4392990e496438299104b24412090e09400a4b8e4d76393518e4d26402389004d2400348e4d063924e8e49263915e8e45763915c8e454a391518ead263b0348ead06391508e41763905100291e3825c8b6d5a3725c8b6d562da5e8b69762da4e8b691a2da3e8b68f62d92a8b64a62d9288b649a2d9258bc9362f24a8bc91a2f2458b64922d8298b609400a43890d7a2b9388ae4d22435a890d5a289388a24d2288388a20d2243528904ea241398904e2241368904d6241348900e6240350028fe11b5a88a54211b568864e211b4e846d3611a5e8469761ea4a87a91a11a5c8744a21d12484696a11a5684695611a548684a21a12484694a11a468468fa17a5c85e9521192a8464a6119288545721515484649a1192584c92a132468464921182984609400a3b81117a0445a8385720e1508381720e05081115a0c9388324d20445281096a0a3508289420a15081095a091288108fa04239810536041418101360485c8121520482c812092040410028de0324c7d8d1a0224c7d8d15f625e7d8969ff95c7fe541f62567f28f1fc9287f2491fc8287f2091f62527d8939f624d7e8971fa2547d88f9f623d7d84a5f61257d80a5f692c7da481f60250028cdf13497c4d15f125d7ce541f12557c4925f12457c4125f104500253de7c597bc911ef04479f145e7a5e79e975e79567b08e1ec23479e539e794679e4f9e793679e4b9e78197a04e1e813079e0540094b788d75e2351788975e2251788935e2245788539e2149788175e205100251dd3459782111d345177e571d325677a571d325574c579d315d74c539d314674c4f9d313d74c4f1d313674c4d5d63497620d1d6341758535d6146758515d612274c4d1d312e7524d1d312d74c065d301500250dc3b5e7448e1d123470ed69c3b567388e1ce2347380e1ce03470ed49c3a3a730971cc25470e8e5c9a4d726915ca144726499c3a3870e8d9c3a3570e8d1c712870e579c52387164a1c512470e549c383970e0d40093f6e6969b9a567068e1b9a4e6e6935b995e6e6569b99566f84f1be1346e6549b99466e64f9b99366e64b9ba85c6ea151b98196e60540093b6a1179a845a6ded71a84596a1161b615c6a1159b4a386d28d1a84526ced71a84516c48e9b12366c6491b11366a1141a824d6a0905aec506ba531a815a6b2d41ad1246b2d01a81566a9141ab1246aad01aa1286a04f9a81396a0135a80410024dda7144664979a6234664949a4c506925319924668e531992456645799915a6865419915667a4f19e93467a4b19e81867a051991526645399914d6644f9991366644b99912d664065999386664c1990150024cd8cb5a65e5418cb5663297995a4c6569118ca5a6329598ca5263293992a5c64a9518ca4a6329198ca426429518c95e63e4d18c9526325298e4506325198c8296320940092f62e8d17f34a5fcd197f25a5fc959892385fc9397f2425fc8f97f23d5fc5797f15a5fc5597f1525fc5397f14a60d161834505fc5197f1425fc4d97f12e600171800545fc0657f0150024ad7d8485f61116d35e5b4d697c15c5b4d596d3525e88d17a1345b4d396d34a5dd161774505dc131770405b4d196d3425b4969752505b49597413c5b456972a505ca5116d1565c28e1711445c24e16d14e5be4f16d1425b44b96d1295b40f56d03100249d4f34a53cd196b14453c9796a23453c9494f24a5a11416814c53c9196713c53c8d96613c53c8d54f15e53c5754f15c58e5514f15a5885416214053c5594f1555708e95c2365705395f1245705095c13a576d015c1365704995c12553c5515a15c5684f15a12c53c54958a385624e14f14e55a5715695455a4b14f14a53c5195395c54e5515381854e0514f14253c4f95215453c4f54f12e5425514f12d53c0654f01500248d3f35d5365413f3554fcd253f3454fc9754b1504fc9553f24a4fc925492454fc9213f2464fc9153f2444fc565461344fc54544a485129113f14a4fc5253f1485084e1421344fc5193f1454fed393f93d4fe4d53f14400213d344594f6511344514d05793415d4d01593404e4d01193403e4d00d93402e4d00b536b494de0d136b414da1353402c4d0099340254d00913401e00212d26b5d4c48e1312344c44e13113449ad453045c49ad352f15049ad1526a5d4b44a12d12449a94526a4d4ac5412b05049a9152695d49a545269494a24d12694149a1392702c49a124008474961111b4594925111b45148e1711b15648a1711b15546c1791b05d46c1391f94c47e5011b04646c0f91d93c4764c11b03646c0b91b02646c0791b01d00210d0fb5e43ed691895c4625410fb564588e1162344584e11613443ed490fa4d43e91512a5c44a9511292844a4910fa3943e8d50f9394411611045043e4d40083f40c5690315640c5390314d42c9210b24442c5210b14440c1790982c4260910305a40c1590305240c1190303e4184f10613040c0d90302e4108e10423040c0990301e0020ed00a4840291100948402510e8c5e3a3168ff35c3a3164e8c583f0970fc2503f0570fc1503a3158e8c523ead70e8c513e60d8e8c503e1160f84503a2938e8a4d3a2930f5c583d7140e8a423a2904e8a403ce900e8a3d3a28d4f0c583c3140f094c3c2500e894e3a2534e894c3b5160ed4503b4930ed2403a2508e89413a2500eb4503a2168ea3503a2158e883e3a20e40083739e130cc94639a130cc945332178cc85d332170e20543880f0e20343880b0e2024332168cc856332154e0036332150dc85c3720f0dc8343720b0dc824372070cc852332138cc84d3320f8d985c366150cc83d3320f0cc83635c170d70543320d4d583d3560d4cc8343320b8d285c34a150d283c34a0d0cc82d3320b0cc82633c170cf05433c0f0cf034332094cc824332078cd05433207400833304d28c1346304978c125a324570c9150304958c792831e490c12523184e0c6134304938c3a5c30e950c392830e490c124a304918c12423044a4c11250020bcaf35a2fe940af3562fa8e0af34e2bcd08af2392f2950af2312bc4f8af13d2e8520ba1442bc178b882c2e2090af05a2bc158af0522bc138af04a2d1160b44502d0530b41402bc118b185c2c6150b182c2c6090af0422bc0d8af02e2bc098af01e0020acad2442b4520ad144270d789c35a2a8d70aa3502a8570aa150270d589c3522a04e0a8134270d389c34a293160a4c50292930a494c2925009c346270d08a323c270928a22402709189c13e2704f49c13c2704c89c1312788e89e2362704c09c02e2728c09c02900209c6cb5a26a9406cb562648e0990341b2d386cb421b28e4972541b28c49603c1b24d894a302520f06c93524e9206c85e1b217491a4a2469186c85c23a1508e84c23a1108e82c23a0906c85a1b21586c8551b21508a05c2281308a0442280b08a0241b21486c84e220170880541b21346c84c212170848542121108482c2120906c84a20c900832301b21188185c2061506c8451ee928801401ee9187f1281ee8f87ba321ee4a47d1441ee4847c1201ee0946c8441e0170780541e01307803c1e00b0780241b21086c83e1da1106c83d1b20b87385c1ce1507384c1ce1106c82d1b20b06c8261c0170700541c0130700441b20946e24a1b89186e1291b20906c81e1b2074008231749786b1341749485d24a1a71405d2461748e85d2361745785d15a1745586593c1964d05d1521908e0642341745386195c1865506193c1864d05d14a1745185d1421744f85d13a1744d85d95c1765505d13200207c4025a1009585b238100938402421008f8592541008c84012e1004b455a48156910561341565504005e1001744e24a1389184e14a14a4d04e1461464d0511281384f84e1321384b84f1441384884e01d1001704005a10015840055100150400521001384985c1261504004a1001184685c11a1504683c11a0d0400421000f84485c1121504003a1000d84185c1061504184c106110400321000984001e00206c3e2480f89103e1440749781d25a0ecd703b3500ec9703b2500749581d2520e48e0392340749381d24a0d716035c500d693035a400d65301d2460749081d23e0748e83313c0748e41d2380c64f01d2360c0570301540748c82f13c0748c42c94d0b25142d1440b24941d2300ac5202b12007457828a300a6480289340a24b01d15209c8c02712c0745282445009050025124092d002412007451822a3008a4b01d13a0824c0211440824801d1360740781da3007a4d01e1200761701d01900205c0125a06e170012560688e01a034004938012420620900123e05e9500123205a0b0011260548c01502c004494141480041781302c00416801056040130100440400f0100340041480104e0041280d4580351400d1400041180a05c0281500a03c0280d00a02c0041080103e0040e8081300040d80505c0141500504c0141100502c0040c80102e0040b40285c00a1500101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 1273 bds_12 (dagTraceF m_12 s_12 7 f_12) (cur_12 0) s_12 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 64 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_2 : treeBlockF 64 96 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_3 : treeBlockF 96 128 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_4 : treeBlockF 128 160 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_5 : treeBlockF 160 192 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_6 : treeBlockF 192 224 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_7 : treeBlockF 224 256 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_8 : treeBlockF 256 288 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_9 : treeBlockF 288 320 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_10 : treeBlockF 320 352 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_11 : treeBlockF 352 384 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_12 : treeBlockF 384 416 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_13 : treeBlockF 416 448 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_14 : treeBlockF 448 480 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_15 : treeBlockF 480 512 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_16 : treeBlockF 512 544 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_17 : treeBlockF 544 576 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_18 : treeBlockF 576 608 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_19 : treeBlockF 608 640 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_20 : treeBlockF 640 672 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_21 : treeBlockF 672 704 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_22 : treeBlockF 704 736 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_23 : treeBlockF 736 768 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_24 : treeBlockF 768 800 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_25 : treeBlockF 800 832 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_26 : treeBlockF 832 864 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_27 : treeBlockF 864 896 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_28 : treeBlockF 896 928 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_29 : treeBlockF 928 960 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_30 : treeBlockF 960 992 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nj_12_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_1 (fun _ h1 h2 => treeBlockF_at nb_12_2 h1 h2)
theorem nj_12_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_2 (fun _ h1 h2 => treeBlockF_at nb_12_3 h1 h2)
theorem nj_12_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_3 (fun _ h1 h2 => treeBlockF_at nb_12_4 h1 h2)
theorem nj_12_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_4 (fun _ h1 h2 => treeBlockF_at nb_12_5 h1 h2)
theorem nj_12_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_5 (fun _ h1 h2 => treeBlockF_at nb_12_6 h1 h2)
theorem nj_12_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_6 (fun _ h1 h2 => treeBlockF_at nb_12_7 h1 h2)
theorem nj_12_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_7 (fun _ h1 h2 => treeBlockF_at nb_12_8 h1 h2)
theorem nj_12_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_8 (fun _ h1 h2 => treeBlockF_at nb_12_9 h1 h2)
theorem nj_12_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_9 (fun _ h1 h2 => treeBlockF_at nb_12_10 h1 h2)
theorem nj_12_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_10 (fun _ h1 h2 => treeBlockF_at nb_12_11 h1 h2)
theorem nj_12_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_11 (fun _ h1 h2 => treeBlockF_at nb_12_12 h1 h2)
theorem nj_12_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_12 (fun _ h1 h2 => treeBlockF_at nb_12_13 h1 h2)
theorem nj_12_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_13 (fun _ h1 h2 => treeBlockF_at nb_12_14 h1 h2)
theorem nj_12_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_14 (fun _ h1 h2 => treeBlockF_at nb_12_15 h1 h2)
theorem nj_12_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_15 (fun _ h1 h2 => treeBlockF_at nb_12_16 h1 h2)
theorem nj_12_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_16 (fun _ h1 h2 => treeBlockF_at nb_12_17 h1 h2)
theorem nj_12_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_17 (fun _ h1 h2 => treeBlockF_at nb_12_18 h1 h2)
theorem nj_12_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_18 (fun _ h1 h2 => treeBlockF_at nb_12_19 h1 h2)
theorem nj_12_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_19 (fun _ h1 h2 => treeBlockF_at nb_12_20 h1 h2)
theorem nj_12_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_20 (fun _ h1 h2 => treeBlockF_at nb_12_21 h1 h2)
theorem nj_12_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_21 (fun _ h1 h2 => treeBlockF_at nb_12_22 h1 h2)
theorem nj_12_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_22 (fun _ h1 h2 => treeBlockF_at nb_12_23 h1 h2)
theorem nj_12_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_23 (fun _ h1 h2 => treeBlockF_at nb_12_24 h1 h2)
theorem nj_12_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_24 (fun _ h1 h2 => treeBlockF_at nb_12_25 h1 h2)
theorem nj_12_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_25 (fun _ h1 h2 => treeBlockF_at nb_12_26 h1 h2)
theorem nj_12_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_26 (fun _ h1 h2 => treeBlockF_at nb_12_27 h1 h2)
theorem nj_12_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_27 (fun _ h1 h2 => treeBlockF_at nb_12_28 h1 h2)
theorem nj_12_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_28 (fun _ h1 h2 => treeBlockF_at nb_12_29 h1 h2)
theorem nj_12_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_29 (fun _ h1 h2 => treeBlockF_at nb_12_30 h1 h2)
theorem nj_12_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_30 (fun _ h1 h2 => treeBlockF_at nb_12_31 h1 h2)
theorem nj_12_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_31 (fun _ h1 h2 => treeBlockF_at nb_12_32 h1 h2)
theorem nj_12_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_32 (fun _ h1 h2 => treeBlockF_at nb_12_33 h1 h2)
theorem nj_12_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_33 (fun _ h1 h2 => treeBlockF_at nb_12_34 h1 h2)
theorem nj_12_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_34 (fun _ h1 h2 => treeBlockF_at nb_12_35 h1 h2)
theorem nj_12_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_35 (fun _ h1 h2 => treeBlockF_at nb_12_36 h1 h2)
theorem nj_12_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_36 (fun _ h1 h2 => treeBlockF_at nb_12_37 h1 h2)
theorem nj_12_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_37 (fun _ h1 h2 => treeBlockF_at nb_12_38 h1 h2)
theorem nj_12_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_38 (fun _ h1 h2 => treeBlockF_at nb_12_39 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1273 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := nj_12_39
theorem lb_12 : LowerBin m_12 s_12 g_12 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xffffffff0000
def s_13 : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def g_13 : Nat := 0x153f131f0000
def ep_13 : Nat := 0x2a000c00000000040c020e000000001030131000000000150010100000
theorem epk_13 : ep_13 = edgePack 0xffffffff0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xffffffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa405106881440a2051027073809c04d06681340980cc025832c09604b025812c08c2c602301102880420a101080820a9600d0001 0x3c0700d85c0341500c81c02c0b00982c0220c00785c01c1500684c0181100581c0125700415400c9500182400605016a5a0589581513e0524c80292d0044a81392604a4941185e0401680f85603a1480e04e0301280b84602a1080a03e0240e8080360140c80382e00a0b40201e0040762ab4f888d2e1b34781cd0dfda4f7da92df124779e90dde23f74a8edb9a376ba8cda694f68052d9714762e50d8393f5c84ed671375684cd4f92f5144ad3512743848d0384f3ec12cf084739e10cda03f3280ecc10372a40cc9802f20e0ac7882716c08c4581f0c406c1701700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01802f0de0bc168ad0581b01602a1540a43482714c123c384700e0182284500811001843004108010001000 0x7a541da34744e1c01c6c0b1a81c664c18854060b0182cc097afa5ab495aca52ac93a9a4aa491a8a429c8fa6a3a968da42328c52a2146844f9f9325e4b8212d7c169e05672139b842680e99036600b8382d6007978194e049281148091582422051402c4c0b12148441310844 11 2047 5 31 10 1023 18 262143
def cc_13_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8b8b8b89c9190908280806b686160605249484140402b282120191811101002 0x2f35cbad42e25cb6941e814b08e2ba34aa572a154740522924a09327a4486492603c9457249546605238188a5021928825120018 8 255 3 7 10 1023 18 262143
def cc_13_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8180b005c2b05602c0580b0150aa0540a81502a04c494320640480846f89f03e07c0e89d03a007808000800 0x1f8aa140147c4a84c09184a20f04877078ec0d1cc2e3905471078e00d06420228246c498d69102c142182411038ce171982a4525a894ad0e56a18ab4214e83285004e9fc9b3e92e7b25a5e49408913d05e790b4f0159d4293a04e6f094dc119b4213503e69074d00d99419320262f04ac6078080eb0944 11 2047 5 31 10 1023 19 524287
def cc_13_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c8390720d49a83506a0cc588b10620c41882c2d80a855028115e280408800c21803005088110018411001 0x4f15c9d2a9384f26c9a4c15c972a8264c1301e4a15c932a92453244a2198148f0a89809234aa1b014b54956891acd1f58a32b02bd5e576b8ae5695aac2ad5655694aa52152a329d4052a7ca34d1429927d2c4ea549b481326325c0a4b6381f460327d054f60a4c013028213002cc805620a43085c884a83c052151a0c81482289020b02c0a1583c 11 2047 5 31 10 1023 19 524287
def cc_13_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c14602205100860c10a080fc23f01d08e026c1340970cb805812c01504a80483240120090048022087282060c10600300006000 0xc04997e912f5a20183411040260b10c125c12c03029e0d2bb9a37695aec2add453b9ca15e13db7275ca4db8c9ac612e29245be17b782eeb05cd40b5a615b482ae7854cd0a59613b202563046c10857c0faf01edd82e650557409828115c81eb703b54950589254954a82a94e512992a59144132481055020aa0495c06258620529c9a5513aa926d504ba98914782e8d044fc069f00c98816060221257090961e814162714457284aa1d014 13 8191 6 63 10 1023 19 524287
def cc_13_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9a8a1a0999898986e6861605958584a4841403938382a282120202020040000 0x3542a6d838db289ba52b70a36d04ad908db00fb5c196a854ce0b9a28eb411b6705ccc47194173242a63840c50b9881530c1661024 8 255 3 7 10 1023 19 524287
def cc_13_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4388310620c4188310585b01602b0d41a429d911220386684c0980284500a00c41802845008110020040004 0x1fe468fc4587da283e8531f2280f804c1980a00c4f0060790335e811ad404d5a006a4fe34e7e9a53dcd19ec684f223e5c91ebd44f52c2724b1357a098bcc0f97c07af302e79014b94089c60427f01a1900b34415198068ef14c74898340151c0028d904c7591a360171d2688e812c6b82e31c051cc078e403c710a4384511b20a8e0048 11 2047 5 31 11 2047 21 2097151
def cc_13_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c8390685d01a0340642c8190310d85a8550290d20a4140623440843081f107c0c01803000300000000000 0x8f85c8f0548e82c8e0246381c8c82c8c024410188a95c8a154408281a82405818218245c01c87018871448894d881458782e5c0228681a1a8160982c6705c6a85497b4a973469693e9593d791355b9324012a1a1269505e9285a92056908529004e8d84a8d0468b8428b036790358982e8902d8602c3482a858268502584824090228401e5b81d831488294482044 11 2047 5 31 10 1023 20 1048575
def cc_13_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01e0344642c8188710601c0170ad0da0b41588df1a0302508a0102200400801002002104008010008c00800 0x9fb499f3419c04a9b0469e83e99832960295e8216024c6623c2603c9c2448215c9b1347c13499a449901ca8a5ea725aa6a56a4252a3a4ea324da2a4ca224aa0a46a02459e2449da428423e5e23d2712d9d1299c925481219b85a9a8569a04e988429683a95839798365e031798268b0254701e150127f84c730248781c96344720349484c940449382c930249182c910247001c7fa34 11 2047 5 31 10 1023 20 1048575
def cc_13_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01d86d80d41d40d40cc2cc0cc0c42c40bc23e03813803803023003003003003002042001c11c0181180180084002000 0x15f144b08a6d805166405ce8022af00d0e00582c0595a23dac91ad5c172ac0a95415c0180a604d36fe68b7c15ebd8a95a0536a629579146bb8a2cc44f9ce2648312a1b8935d817ae60b571056b58295a813ad009b6703e8b81d5980d9820656302eb1016d740b0da0555c026ad812d600902a0455501ea980ec10112a04994f244a612652c91294251491245f9222fc912868b1424507c0264cc0c180498bd23c 12 4095 6 63 11 2047 21 2097151
def cc_13_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8c8bab1b0a9a8a1a0a0a0929089888888888865525042393130301409080100 0xbf144be844b9014bd04cbc04cba82cba024b9050b803cb7834b702cb6824b601c662387fa34b4b44018446024c63830b295cb21541c0240c81822824af818 8 255 3 7 10 1023 20 1048575
def cc_13_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808618608418408218208208207e247c4604604224204204013e13e03e03e03e03e03c13c03a13813610b6062060003 0xab82e55c1717e4881602c228126ccd376468bb115ad80ab6bc53b5a29b83145a98a16a017b4e0bba005ccf82d67815b3a0ab9c054cd82966811b0608b9903e8d81d6600d9900659702e37815658098300459501ea980ee4c523242898f05cc301a6201330c6a00324c0182664517b208b58e456c6a2960cd3aaa69b8c24da2124bdc917164838a14d500a4948517122838705ac282b61013ad409b8403ec181cde40caee062c0044ad012600531d226159024 12 4095 5 31 11 2047 21 2097151
def cc_13_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c48c08c08c07c87a17a07a076274139e3803613222e22a22a0262260241240221185142140121120101100100046002 0xe014cdf9407c04c75820de93ede132dd83e75832d7029b48214281a1d8161d014c7a44db844c4034e735ee5b5ae5356e2b52cab4eb434d7f23de223ae1a39e1238e0a36df235dd2349da312b13ddc939dc1354d131db05eda852d784ad6849c2046b4041c2036cd0359a02e750224201a1c8165f84cd495cb6014be85cd104cd085cbd034d7344bc044d5038d5144d6148d5944d4858d1054b6048ab054aa01cd2038d2144d314ad2946d184ad1046d083eaa032ab054b901c 12 4095 5 31 10 1023 20 1048575
def cc_13_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01586b0541a05402614c094328250481901202309782c0580b0122202400801002001942084008000800000 0xef05cee05c1214830944eca5401854b90400495c01814f025defa55ec15de815aee956ed955da94ebd942ed05eec05deb84ecd84aeb046b5842ea83e9083aea03666832e982e3a82ae90260e822e881ee801de6a38e6234c785ce4a38e4234e3938e3134c30347fa346624cb4a3c 11 2047 5 31 10 1023 20 1048575
def cc_13_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa409e39e09e09c198298098061c5e15e05e05835615605605225205204c34a14a04814614604414404023e103e001000 0x7fc8e1fe2345b00e0e00300205501e0188189760525580c57a0115d788555d01526c4529871464dc4f8ed13221c4a83e126800159e20557f41399f04a7f0119730427ec0f92503a7e80d8d40327e40b87902a7e0098200227dc079d001d559151f41387cc4d186034558d71f02347bc0e1ed1487b051104044354951e90483551403d01400cd71e403400c171e245e745175f535d72cd658e3557c8d45f13497b8d05eb25d538965012557a8945e824d79c915e615d2b45645a155794545e305e768175e304e788125dd04276c105b003a6140d93502e3b00888601a0f005809054 12 4095 5 31 11 2047 22 4194303
def cc_13_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc806401f4cf41780b90dc80dc26a13405982cc0640b201900bc35e02f01780b815c02e0121419e0c004082000820400008000000 0x9a496a6825699c93a662428bc8f62d23a98c8da6123597c57a5e15d96c5725515a95055a531559485524c15292c53a4814d91c5324114a8fc51a3c1458dc512311428c04fa2f13d8b84ba2d12d2c40b43f0252400762801a89c0662401887c05a1e0158740500a0118345520c14455cd521a23482c5515745063c170ce4548285520914433897061144090d71d934c7900d20c1248348e60b2318284f6091358100ea020397900d9d90316dc0b97e0227dd179d845d86cd6619351644d361834985cd15c53418589761525540c9361424984c915482411805361214a8445261014883c51a0e145820510a414180c16a0105978c159d805178c11a000456d80f97c0322204a00805c810511de044808951dc054 13 8191 6 63 11 2047 22 4194303
def cc_13_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x88441dae8743a1d0be5c2e170b85c255208944205008040200ba4a241205828140a05005 0x8f95c8f5548d14c8a418880148ed4a8e9468e53e8e1322c81d104158d95c8d5548d14c8cc188c81400d3400d248b15c8ad548a94c8a5440cc141012404c2c8994a895464341d1001588c5c888548844c8804402c1c 9 511 3 7 9 511 20 1048575
def cc_13_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xede8e8dad8d8d8d8d8b5b08d888888888888656060603d383838383838151002 0x969549294c8f9448b01888c149754a97146969549654c9614495c18958149455c9254c8f5448ac18888149455c9414c93d4493818934149295c92554911448a818884149195c915549114490c1890814901408e53c 8 255 3 7 9 511 20 1048575
def cc_13_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01a0321640c8190320640c81696d0562a8340a80500985286504a037050c718c1142280500620c010420002 0x9f80e27d0349e9162794509e05327704c9d81000313c9bc0f00313c0448f26f03c9bc07a640121300f28635ea14d6a803569fcd4a7c34e9ecd2a753469d0d0a7223e8b88f67313e8c04f67312e9c84a6631229844867103e9c00f66e03c1a40e44b0359b40ca6c0319ac0c23b144980492260189705323a134894062391449004926513c9900f26213c97055260148 11 2047 5 31 11 2047 22 4194303
def cc_13_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb03586b0560ac1582b0503a0140280500a0119630460844d99b03601e8380700e01062004008010020002000 0x1329249889a4c04b2990314c014a54ae5285524025949818a480a0980f0110612895c968aa46853244288058180cc0a53c8fa9d47b392358b51953857a9b2b54d156a5ca952c53a9129548146a3ca151c4da7226b4692e8b49692c0768c0334581504808d125128809143844a11ae506d42820b940850 11 2047 5 31 10 1023 21 2097151
def cc_13_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608608038008007847617607604b64a04a04434404404404404404404404404403a53a03a038136136034134001a 0x240130af40f2bc030ae8572b91540640603a01400c492bf24dadc92acc246b28916a223e9988cac915eb2056ac7156b0454ac014eafc536be13ea3c4eabb1368c44cab812eadc4b49a01dad8066b501505404689144acc122b2044aad162aa4509e0532a904caa01028915c9e04d043024ac497ab025aabc95aae252ab493aac24aa9c91aa6242a348fa2f23da9456aa4156a8c53aa2142a784ea9d1399cc4da2f1319cc49a8e1251380b6a1029a80094650212cc07442015 12 4095 5 31 11 2047 22 4194303
def cc_13_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1592b0560a0740270ce0983302604a190318630441234400708e0182300600c0180300600c018009410001 0x2e125cb80942df05cb78142d4134b700e2db03491091244340b50d400324c00c53045024b8d17ae245ab7515ada452b44d3ab834db64936ac2499d4916d8241b5c8f6d6235b5456ad3156b4853ac014db484fad1139b304caca131b401346f049148116cf0412d007444015b34532cb14cb184f2c5134b104b2c3018b0805003144 11 2047 5 31 11 2047 22 4194303
def cc_13_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd42d40d40c83c80bc3bc0bc0bc0b03b00b00b00b00b00b00a439c29c09c08c48c08c0803800800020000000000000000 0x60052aff28d5c954bf40c5f8052ba2b977818ba00a574572f70317b014bc0ae5de5503a02823924058165d852aeb28caf01d11c0add2172e80a80c81cc192d60a95b0449d81a4db4522d6e90b022bd8095dbf8ae5f656afa2ad7c955be0aa5ea54af428d68945bcc9f5224eaf226d20932bc49756e4b4b505a230252800eddc06aed03375018b9c0b5cc056e50280c011 12 4095 6 63 10 1023 21 2097151
def cc_13_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9209209208a48818808805985805805805805805805804e54c14c04a14814614604601781220e20c10a1062003000000 0x18f94dc78a563a51b1c28a0f01cca12ee4496b2c4ad95255ca4af6505772729d7a94ac98a358250b2527d4b93ac909b4984cb2325d9112d2900ee4206b200338d818c680b632057180280e811c4d1c6248d2d426988838c401a468d130d2811a24c9e0a662cd7b156b58a356c3da95e2d3abf69b8724dc3122cf88f70b47385235a9918e0852b0329369146afca0da44daf426b5192e99c910ac0f709073840351b418d88492ec0517f94cbac0c59a4d2cb2897f954b10a4572552f003174814 12 4095 5 31 10 1023 21 2097151
def cc_13_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01dc1dc0dc0dc0d03cc1c81c80c80c02bc1b81b41ac2ac02e02c02422401c21c01421401401401401400c2003000000 0x2d4134ae4d733c234cec4e33a038a245125a254cd8523350489691400335c00c570084541845533145ec8d1773f35dc54d66dd355cf8d473d349ce4d073825dac096680255cdc9473424dccc9173215eca45773214ecc45272c142ca85070513ab4c4daa412e9a048b3005d1e41645a055cbc1460504977c104890190b00472d15cc740632b15cc7006003154c7c06003124c780631f15cc784b03d014 12 4095 6 63 11 2047 22 4194303
def cc_13_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xb809149009009008a38a08a08a08438408028007e17e07e07c149a4614414404214204204204203c338238036103a001 0xd90d376234adc4d1b6f345db897b6d25adb095b66252d9493b6424dd8c8fb6223da984b761129d80496311214ec0b75f029d78094c1021ae8d535b234d680e2ba450d5c173560509451535404894497009450d0d17b2845dd70d6759351b8cd3758349d54d170f341d4c97752255a1893751249d40916ae241d3056b4b159cc855b28151cc851b4a145818165e00511801374f049d3811475041cb45132b154b104e260130d180f3450300780603d0140904834c25ed2c97731255c8894b0624ab5491aa523e9a48cb4a156cc45574914ebec52b48146b2050b4713ea6c4eb441369544cb4312ec884b48a0290b4084ad01dd0806741015080046b9454 12 4095 5 31 11 2047 22 4194303
def cc_13_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8603e15d08d846c03601b00d80622b10188026812008044001c10e007003801c00e007003801c004282000820400008000000000 0x381458e01140c734cdfc1337e0402fcd10ff2446000c0ef0206008e93d2363bc4e9bb136de916379450de0533771403e0133a045ee7d16b9d459e7116397456e5914b94451e491438c34ed8cd379025ae3895b8d24ed949378d23ee308e771232dbc8c78914ee205378714ca4452675145e1050b83141e085030c13db584d77d04edf01377b04c46c124f7045dd810b75041dd0101b20395fc0c52e0293b80877224cdc09336b23cda84a369124da00a36702400c91003234 13 8191 6 63 11 2047 22 4194303
def cc_13_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x9441601008040200dd653214aa0492411288409e4e270381349048241204a12010000000 0x39e35ce2c57386150e041737a050e551739b15ce685439905ce6014391258e3c8d39535ce2857385150e0017379050e448eb93236e451438f35000c9300324ce2d1638a450900d337f04cde010386458e151427814cdf813377040c3493244144c344f638135 9 511 3 7 11 2047 22 4194303
def cc_13_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9229016185e15e05c15a15a05a05a05a05055005004c24c04c04064004004004004003c23a10b80a00a00a00a0005000 0x3c005cefc150c0340f38d7bcd35af30d5bc7352eb0d3b6434dee492bb8249e3491b64241e348dbad235c38536d71459f04f7c2139f044d68f1316cc125810413f80f7be039ef40d517031dac8d372234dc09136b248edc523b6144ed4123b4044ec80a3b1024e551639e4509e0532401403e0130c7040ea40b3a80243308c3bb35aee8d5bb934eee0d378c345d88d0bb325eec096baf256eb894bad246e30917ac23ed888f6ac12deac4a7aa1259044852f0393c00c54402de9c0a7a60253200879e45ce90523a3144e88123a1044 12 4095 5 31 11 2047 22 4194303
def cc_13_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8350290ca49032024048084708200c0080100200156280500a0140280500a00a5140280500a000a00000000 0x3df25cf7497260148a24510e004841011003254e79143d804cf5c10003234f85167e0451f68d77d435af78d5bdc355f6c97bda25df6493bae24af5891b66242f548fbd423dab84b7d3129f484964c1215200b7d1029f40094cd021e3c8d3cb138f284d3c9038f200d3c615cf145523414cf10063c3014 11 2047 5 31 11 2047 22 4194303
def cc_13_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01e0030010207e0bf01f02f41780bc01d82e817403a01d00e8074022611008414009f04f807c03e01c0ce006c102d0100002000 0x380d320001c3ff0347e48bcf69175d01a6c0d34981868af1cd05fb92d3f62597d44acf68945f51233f52456a62bacd0555430a6c0b14a814293024522040a340714580c288a5c5050b02e9e805520609b00c12a01024c010487fc08cff4115fe02212104172a488fe4d11ef9223dd2546d6470e55161fd22cbf84517ee6bcfd8d75f49aabd4352776694e40d19fa92b3e92557e849cec0929f992336d2427e447cf508f558096bf11297e024a954484a7016bef0297dc04a350085c791a00335c0064b8968551f380c3e60141aa0a8fa5179eaa2ebec35d79a6b2e5cd55f59a8bea25e7b64bafa8939f4924bde2427b8482ee88e9c711b3e815d5362b2a00555f28a8b5214d66628af901749282c9010557c60a2854134f3822b9e244 13 8191 6 63 11 2047 23 8388607
def cc_13_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9204902481240920490220b0827c23e01f00f807c03915c80e4027313009804031c10c0848624012009004801830810010000000 0x41c2388364690684e20c89a1860343de2a855c171ad0a6b3a14534609a7bc114b611e41512882824904c0a20901242f45d85a8b50d115a18a2ac3035e85e6bb0b8d3a169a6bf82597c04a2f1c8f61611d42b2398544710a48da1411ac272346cc462d645759c8aab0f13d84827508c4e61109c41f13683c26b0744d160898a1905d3dc0aa7140f60c01d41703982c0710440da0801ac0f0342d6062a245120282440004466c4a89445712e8a6b361454c06990100e1ff81a405148808288410110f48aa0ce05c6a829acd45146d0269e9045 13 8191 6 63 11 2047 23 8388607
def cc_13_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408028008007c27a17a07a04b84a04814804804424404214204013653603602c52821c61c01c01250e20a20a00a0005 0xb922e43b35c8764730c88c4c782e44245e85c8bb10cd7a181aec4334e8846930d0d0a189a0c4125d7604b2e5c95620128c3f15d5f62b2b745561f0a8c3d05e8780bb0e8170cf82c98e0558720a50e01461b82843535c8666b90c8170019aa00334471e4690984e21089a41c03882a068dac8f212894420124836051050091cf1a83f92587f2492e4c905ad8a6b3c14543409a7c01161311c4252345a82690680e20981a33b2545742b8c005359d8a2ac423c8422510804920c814412024 12 4095 5 31 11 2047 23 8388607
def cc_13_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808808808808808806145e15c15824c64c04c04c04c04c04254204203c33c03a13a007a041002000000000 0x8a28bd0bd1762a1ad4533598866ad0bcd46219a345234574049b16c9262d122bae2415c629b1645262c0a2af514132209b15c1262b02299b04186a6890ccd50c782e1720506d6470e3c8d16209c2d41342d80706180d1ca9ac44f13c89c2611340f2260182b9154894031124050ab02a45445e8a68bb10915616a294523568846ab144d3a169a6bfa2597c24a2f348f62811cc4b2356da462d705759e8aab1513d89027311c4d564098a1b05d3e20aa72c0f62301cc450352e606200cd70019ae43b05c 12 4095 5 31 11 2047 23 8388607
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_13_34 (Nat.sub p 1088)) (cc_13_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_13_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_13_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_13_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_13_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_13_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_13_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_13_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_13_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_13_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_13_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_13_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_13_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_13_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_13_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_13_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_13_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_13_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_13_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_13_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_13_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_13_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_13_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_13_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_13_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_13_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_13_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_13_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_13_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_13_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_13_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_13_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_13_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x8ac9262b2458ac5262b1458ac1262b045002d3e22c5e88b17622b5688ad3a22a398984f2261308980f22603088a8d6248188920522293988a4d62283988a0d400b4b86ed3a1bb4986e9761ba5186e5761b95186e17a1b85d8768e61b85c86e14a1b85186e14000b4786ad7207c56864d721905c81f15607b5e81ed7607b4e81ed3607a3a81e8e607a3881e8da07a3581e8d212a3884a8d20793a81e4e6079388404a21012481e4da0793581e4d20ca388328d20c9388324d20783a81e0e6078388244a2091248240a20902481e0da0783581e0d000b437f8d25fe3457f8529fe1497f8521fe1467f8515fe144808522021447f8129fe0497f8121ff8387fe0d1fe0467f8115fe04400293df74597f2d11f74517dcd79f735d7dc959f724e7dc919f723e7dc4a5f71257dc0a5f702500292df1b5d7c6d45f1a4e7c6925f195d7cc061f30147c6545f185d7c614400a477a1165e84517be971e83567ba971e83557a0979e825d7a0939eb84c7ae101e82467a08f9e823d7a04a5e81257a00a5e802500290ddeb5e77ad69deb567904e1e41347900e1e403477ad49e195c786551e1818786051de93977a4d5df85c77e151de83977a0d400a3f74cd69d335674cd39d334d768521da144768121da04474c979d8828762091d325a74c959d325274c919d323e74c4a5d31257500b1d402474c0a5d30250028edd0948742511d0848742111ba45e6e9169cf35c6e9165ba458730571cc150730171cc0506e9159ba45272ad71ba4517268d9ba450723141ba25a71ed41ba2566e88f9ba239715161c54506e8539ba14d6e8531c2c5870b141ba1426e8505ba1406fd161bf4506fc131bf0406e8139ba04d6e8131bbc586ef141bb94c6ee501ba0426e8105ba0400028ddb924c6bcd19b824c6bcd15af25e6bc969af2566ce8f1b39286ce491b38286ce091af2526bc939af24d6bc8f9af23d6bc4a5af1256bc0a5af0250028cda73596b48d1ad03869cd45a73496ac171ab05069cd15aa04869c975a725569c925a724569c125a704500253da0a5e682975a0956682539a09466824f9a283c68a0c1a09366824b9a08196820540094b65ed7597b5165ed259d2346744e19d03865ed0597a5d65e9459a94866a12197a4d65e9159794e65e5259785d65e1440094765a5718c2566565718c2556305798c15d6305398c1466304f98c1366304b98c12d6300698c0196385358e14a6385198e1456300618c0166300558c01400250d8435e610d69843566208e1882346200e188034610d498424d61a501842456108e5842356100e5840350024fd72a5a5ca95972a4e5ca9357295e5ca5757f94a5fe5197295c5f80617e0145ca569729565ca555729545ec0617b0145ca549729465ca4f9729365ca4b97795c5de5517281a5ca0657594a5d6519728185d0171740545ca059728155ca0500093b59f17967c5a5bc9716f2505bc1716f05059f1596d8385b60d167c5259e93567a4159e8f567a3559e5696a35059e5596793e59e4e56784d59e1040093759a5315aa465965315aa4556a5795a95a56a5596113c5844d16112c5840616101456a5495a94e56a5355a93e5780f15e03056a4d95c95c5725515a92e56a4b55a81956a05400933564121590445409795025a540959502525409395024a55116154450550131540405409195024254056950156540539501425400a5500250024bd45a3e5168f54595e516569459565300614c0145165494594e524571491545240614901451652945946516509459365164b9458195160540092b50e5114384850e11135b5e4d6d6940b5c502d414085c50214135b564d6d493e8384fa0d135b4e4d6d293b4584ed1413b14c4ec1313b0404d6d1935b424d64b9359294d60f93583d4de0793583c4d60c9358314d60c00092743a9690ea5643a9390ea424c84f13203c43a8d93113c43a8d53014843a5790e95d4b85292e14643a5712b1544ac5312b1444ac0612b01443a5690e95643a5550e95449a5712694c49a5112681849a0510e95243a5392495c4925510e94d43a5312115c484551211444840612101443a5292014043a5191e95c47a5510e9454705291c1464704f91c13243a5111915c4645511914c4640611901443a5090e93e43a4f50e92e43a4b51495c4525511494c4525110e81a43a0651294a44a5190e818440171100544401311004443a0590e81543a05000923410d650d234410d4504349410d150425d410955042494109150414a41052504148410519041454128e5061244128c50493d4124d50414400213cfba5d3ee955021443ee579012543ee574fb8563fc8e0ff2343ee138fb8463ee0f8fb8363ee0b8fb8263ee0780084b3c4d74f99383e64d0f13513c4d24f7a343de0e0f13413d8520f61443c4974f12513d2120f124d3c4914f115d3c4544f20343c4138f104900211ce825d3a0954ef05c3a0558ee05c3a0554e805e3b2950e805d3a0138e80463a00f8e80363a00b8e80263a0078e801d00210cdab5e3988e0e623436ad68dab5638c8e0e323438c4e0e313436ad48daa3a36a8e4daa3836a8d8df94c37e500daa353764f8dd9323760f8daa3436a4e4da93536e110da85e36a1480083f32ad34cab4532a568ca95632a538d734432a534d4948352510d5144352160ca85e32a174d094a342518d2144342128d08463420f8ca85c32a168ca85632a154ca85432a148ca84632a0f8ca83632a0b8ca82632a0780083b324520c9144307178c1c5a31e170c1c56307148c1a4d306904c194d306504c404c306168c3350306158c183e3060e4008372a6d34c014c2a6d14be9442fa110a995e2a6548bd04c2a6518bc04c2a6514a985e2e80b0ba0242a6168b90502a6158b603c2d80d0b602c2d8090b601c2a6148a984e2d2d10a984d2a60f8a98362c8570b21542a60b8a982d2bc534af1452be510af01a2a60b0a98262a6094aca3d2b28d4a98242ac170ab0542a6078aa15c2a607400833262978a7a4c29e91098a5a262958a4a4c292910a492829249098a5226293898a4d26293098a4a285160a145026291898a4527ad249eb4127a0f898a44262908989292624949c2442621689b1342621589884e2649109901c2621080082f210d28843462104f8963442104f48405e24c1309304424c0b093024210168840562440b0910242101488404e2381708e0542380b08e024210128840462300b08c024210108840362285708a1542100b88402d21a5348694521a0b88714421a0688402c210098840252100908401e0020ac82148208510820441e4d787935a1e4d58793521fe8d07934e1e4d287c4581f11407c14c1f05007c04c1e4d18793421e44f4791311e40b87902900209c5bb4a1de5305bb4616e5685b9561d68d05b94e1d0d107412c16e5087303c16e4d87203c16e4d4701481c05107004816e1785b85d1ae5286b9461b65106b84a1ae1186b83e1ae0c85b85c1aa1505b85a16e1585b8551a08e86823616e1506705c16e1486623816e1386485c1921505b84a18e1005b846184170610541840b06102416e1085fa4c17e9105b83e17ad105b83d16e0b85b82616e0785c12c16e07400823118928462461188f8591441188c84615e1185744615c118568461561185545313a14c4d85312e14e4d053122118550461521185385095c1425504614a1185184d95c1365504d93c1364d0461421184f84b95c12e5504613a1184d84895c1225504894c1225104613211e1504603e11a5504603200207c31a5a0c6958442540c65683195610a8d03194e0c6508411441020b03193a0c64d83f1540c64b83e2540c64b43185e0c6168318560ec0f03b0340c61483184e0e0170380540e00f0380340c6128318460c610835a4c0d69103183e0c60e8318360cc170330540c60c8318260c60780081b0c251017a5e05e9682db5c0b6d402da5c0b694017a5605e9482ba380ae8d017a4e0a85702a15405e92817a4605e90827a4c09e91017a3e05e8e82603c05e8d82495c09255017a3208e0601794a08a500179460864a01793e0805102001805e4c81785a07a540178560748d01d13805e1381c01c05e1081a82c06a0701783a0664c0178360621501781e05e06400817004968012560560900113e0044c81402c0044981302c004494121480041781084c0421100105a0041580f01c0041480104e0321700c8540320700104a0041180b02c0041080103e0260b00103a0220c001036016170058540161300584401607001032010570041540040b8032540040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 1116 bds_13 (dagTraceF m_13 s_13 7 f_13) (cur_13 0) s_13 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 64 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_2 : treeBlockF 64 96 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_3 : treeBlockF 96 128 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_4 : treeBlockF 128 160 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_5 : treeBlockF 160 192 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_6 : treeBlockF 192 224 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_7 : treeBlockF 224 256 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_8 : treeBlockF 256 288 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_9 : treeBlockF 288 320 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_10 : treeBlockF 320 352 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_11 : treeBlockF 352 384 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_12 : treeBlockF 384 416 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_13 : treeBlockF 416 448 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_14 : treeBlockF 448 480 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_15 : treeBlockF 480 512 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_16 : treeBlockF 512 544 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_17 : treeBlockF 544 576 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_18 : treeBlockF 576 608 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_19 : treeBlockF 608 640 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_20 : treeBlockF 640 672 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_21 : treeBlockF 672 704 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_22 : treeBlockF 704 736 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_23 : treeBlockF 736 768 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_24 : treeBlockF 768 800 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_25 : treeBlockF 800 832 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_26 : treeBlockF 832 864 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_27 : treeBlockF 864 896 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_28 : treeBlockF 896 928 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_29 : treeBlockF 928 960 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_30 : treeBlockF 960 992 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_34 : treeBlockF 1088 1116 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nj_13_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_1 (fun _ h1 h2 => treeBlockF_at nb_13_2 h1 h2)
theorem nj_13_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_2 (fun _ h1 h2 => treeBlockF_at nb_13_3 h1 h2)
theorem nj_13_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_3 (fun _ h1 h2 => treeBlockF_at nb_13_4 h1 h2)
theorem nj_13_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_4 (fun _ h1 h2 => treeBlockF_at nb_13_5 h1 h2)
theorem nj_13_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_5 (fun _ h1 h2 => treeBlockF_at nb_13_6 h1 h2)
theorem nj_13_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_6 (fun _ h1 h2 => treeBlockF_at nb_13_7 h1 h2)
theorem nj_13_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_7 (fun _ h1 h2 => treeBlockF_at nb_13_8 h1 h2)
theorem nj_13_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_8 (fun _ h1 h2 => treeBlockF_at nb_13_9 h1 h2)
theorem nj_13_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_9 (fun _ h1 h2 => treeBlockF_at nb_13_10 h1 h2)
theorem nj_13_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_10 (fun _ h1 h2 => treeBlockF_at nb_13_11 h1 h2)
theorem nj_13_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_11 (fun _ h1 h2 => treeBlockF_at nb_13_12 h1 h2)
theorem nj_13_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_12 (fun _ h1 h2 => treeBlockF_at nb_13_13 h1 h2)
theorem nj_13_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_13 (fun _ h1 h2 => treeBlockF_at nb_13_14 h1 h2)
theorem nj_13_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_14 (fun _ h1 h2 => treeBlockF_at nb_13_15 h1 h2)
theorem nj_13_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_15 (fun _ h1 h2 => treeBlockF_at nb_13_16 h1 h2)
theorem nj_13_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_16 (fun _ h1 h2 => treeBlockF_at nb_13_17 h1 h2)
theorem nj_13_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_17 (fun _ h1 h2 => treeBlockF_at nb_13_18 h1 h2)
theorem nj_13_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_18 (fun _ h1 h2 => treeBlockF_at nb_13_19 h1 h2)
theorem nj_13_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_19 (fun _ h1 h2 => treeBlockF_at nb_13_20 h1 h2)
theorem nj_13_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_20 (fun _ h1 h2 => treeBlockF_at nb_13_21 h1 h2)
theorem nj_13_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_21 (fun _ h1 h2 => treeBlockF_at nb_13_22 h1 h2)
theorem nj_13_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_22 (fun _ h1 h2 => treeBlockF_at nb_13_23 h1 h2)
theorem nj_13_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_23 (fun _ h1 h2 => treeBlockF_at nb_13_24 h1 h2)
theorem nj_13_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_24 (fun _ h1 h2 => treeBlockF_at nb_13_25 h1 h2)
theorem nj_13_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_25 (fun _ h1 h2 => treeBlockF_at nb_13_26 h1 h2)
theorem nj_13_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_26 (fun _ h1 h2 => treeBlockF_at nb_13_27 h1 h2)
theorem nj_13_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_27 (fun _ h1 h2 => treeBlockF_at nb_13_28 h1 h2)
theorem nj_13_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_28 (fun _ h1 h2 => treeBlockF_at nb_13_29 h1 h2)
theorem nj_13_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_29 (fun _ h1 h2 => treeBlockF_at nb_13_30 h1 h2)
theorem nj_13_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_30 (fun _ h1 h2 => treeBlockF_at nb_13_31 h1 h2)
theorem nj_13_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_31 (fun _ h1 h2 => treeBlockF_at nb_13_32 h1 h2)
theorem nj_13_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_32 (fun _ h1 h2 => treeBlockF_at nb_13_33 h1 h2)
theorem nj_13_34 : ∀ i, 0 ≤ i → i < 1116 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_33 (fun _ h1 h2 => treeBlockF_at nb_13_34 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 1116 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1116 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := nj_13_34
theorem lb_13 : LowerBin m_13 s_13 g_13 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def g_14 : Nat := 0x111f153f131f57ff
def ep_14 : Nat := 0x20042c000000420000044e0000e002a000c00a8000e040c020e020011101030131002001110150010105400
theorem epk_14 : ep_14 = edgePack fullMask g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_11, s_11, 8, g_11), (m_9, s_9, 8, g_9), (m_6, s_6, 8, g_6), (m_2, s_2, 7, g_2), (m_10, s_10, 8, g_10), (m_3, s_3, 7, g_3), (m_12, s_12, 8, g_12), (m_8, s_8, 8, g_8), (m_13, s_13, 8, g_13), (m_4, s_4, 7, g_4), (m_5, s_5, 7, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_11
  · exact lb_9
  · exact lb_6
  · exact lb_2
  · exact lb_10
  · exact lb_3
  · exact lb_12
  · exact lb_8
  · exact lb_13
  · exact lb_4
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x977a5c09509dde5b716815904f5c01f0001 0x3c6e0c6a4c660c62645e0c5d0b5a0b590b560b510b4673456a5d6a550a4d6a495a450a41094d894919450941084d084a784978480846284528440841193819344c6a4c660c5e0c5d0c550c524b6e0b6a3b660b6273560b55634e0b4d0a3d5a396a350a31093d193989350931083d083a2839283808367835783408313d6e3d6a3d664d620c5e0c5d4b6a4b660b5e0b5d0b4e0b49334223415a5d5a595a556a516a4d6a45195d19591955a951b85d2859285528510b5c0b5c0c5d0c5a345624553b6e3b6a4b663b620b5e0b5d0b4e0b4d5a3d5a396a355a31193d193a19391938a936a935a9341931283db839283528313c5f3c5b3c573c534b5f4b5b4b574b53834f534b434713434a5f4a5b4a574a536a4f6a4b6a476a435a3f5a3b5a375a33495f495b49574953894f894b89478943193f193b19371933692f692b69276923485f485b48574853284f284b28472843783f783b78377833682f682b68276823981f981b98179813003f 14 16383 6 63 11 2047 16 65535
def f_14 : Nat → Nat × Nat := unpackForestF 0xb4fcd5b34e2d2cb4751594552d0c03f 3 11
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 fullMask g_14 ep_14 9 bds_14 (dagTraceF fullMask rootStock 8 f_14) (cur_14 0) rootStock 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14 : treeBlockF 0 9 (dagCheckNodeV4 fullMask g_14 ep_14 bds_14 9 (dagTraceF fullMask rootStock 8 f_14) cur_14) = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 fullMask g_14 ep_14 bds_14 9 (dagTraceF fullMask rootStock 8 f_14) cur_14) i = true := fun _ h1 h2 => treeBlockF_at nb_14 h1 h2
theorem lb_14 : LowerBin fullMask rootStock g_14 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def wg : List Gate := [⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [14, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3974146048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717568 * 2 ^ 32 + 3974146048)) (10 - 1) := by
  rw [show canon fullMask (4007717568 * 2 ^ 32 + 3974146048) = g_14 by decide]
  exact lb_14

end PEqualNP.Outside.L_meta_123286

theorem PEqualNP.Outside.L_meta_123286 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3974146048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3974146048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123286.table2_from_lowerBin (4007717568 * 2 ^ 32 + 3974146048) 10 PEqualNP.Outside.L_meta_123286.root_lb PEqualNP.Outside.L_meta_123286.wg 15 rfl PEqualNP.Outside.L_meta_123286.wfits PEqualNP.Outside.L_meta_123286.weval
