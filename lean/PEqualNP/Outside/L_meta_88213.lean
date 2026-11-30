import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88213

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

def m_0 : Nat := 0xc0c00000c0c0000
def s_0 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_0 : Nat := 0x40000040c0000
def ep_0 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_0 : ep_0 = edgePack 0xc0c00000c0c0000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xcc000000cc
def s_1 : List Nat := [0x4400000044, 0xc0000000c, 0xcc]
def g_1 : Nat := 0x40000004c
def ep_1 : Nat := 0x4800000000000000000000000000000000000000040000000800000000000000000000000400000040
theorem epk_1 : ep_1 = edgePack 0xcc000000cc g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xcc000000cc &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf000f0000000000
def s_2 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_2 : Nat := 0x100070000000000
def ep_2 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_2 : ep_2 = edgePack 0xf000f0000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xcccc
def s_3 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_3 : Nat := 0x44c
def ep_3 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_3 : ep_3 = edgePack 0xcccc g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_5 : Nat := 0xff00
def s_5 : List Nat := [0x5500, 0x3300, 0xf00]
def g_5 : Nat := 0x1700
def ep_5 : Nat := 0x60000000000000012000000000000001400
theorem epk_5 : ep_5 = edgePack 0xff00 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xff00000000
def s_6 : List Nat := [0x5500000000, 0x3300000000, 0xf00000000]
def g_6 : Nat := 0x1700000000
def ep_6 : Nat := 0x60000000000000012000000000000001400000000
theorem epk_6 : ep_6 = edgePack 0xff00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_8 : Nat := 0xff000000000000
def s_8 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_8 : Nat := 0x17000000000000
def ep_8 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_8 : ep_8 = edgePack 0xff000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x4444444444444444
def s_9 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_9 : Nat := 0x4040404040444
def ep_9 : Nat := 0x400004000000400000000400004000000000040000404040404040000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x4444444444444444 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cc_9_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_9_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_9_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_9 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_9_2 (Nat.sub p 64)) (cc_9_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_9_0 p) (Nat.blt p 32)
def f_9 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 64 bds_9 (dagTraceF m_9 s_9 5 f_9) (cur_9 0) s_9 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_0 : treeBlockF 0 32 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_1 : treeBlockF 32 64 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) = true := by decide +kernel
theorem nj_9_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_9_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_9_1 h1 h2)
theorem nc_9 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) i = true := nj_9_1
theorem lb_9 : LowerBin m_9 s_9 g_9 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xc0c0c0c0c0c0c0c
def s_10 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_10 : Nat := 0x40404040c040c
def ep_10 : Nat := 0x408000800000400000000000004000000080008000000000000000000000000000000000004040404000400
theorem epk_10 : ep_10 = edgePack 0xc0c0c0c0c0c0c0c g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcc00cc00cc00cc
def s_11 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_11 : Nat := 0x40004000c004c
def ep_11 : Nat := 0x800480000000000000040000000000000000000040004000c000800000000000000000004000400000040
theorem epk_11 : ep_11 = edgePack 0xcc00cc00cc00cc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_12 : Nat := 0x100070005000700
def ep_12 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcccc0000cccc
def s_13 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_13 : Nat := 0x4040000044c
def ep_13 : Nat := 0x4800000000000000000000000000000048000004040000040800000000000000000000040400000440
theorem epk_13 : ep_13 = edgePack 0xcccc0000cccc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcccc0000cccc0000
def s_14 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_14 : Nat := 0x40000040c0000
def ep_14 : Nat := 0x40800000000000000000000000400000008000000040000040c000000000000000000000004000004000000
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_14 : ∀ b ∈ bds_14, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f0000
def s_15 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_15 : Nat := 0x1070000050f0000
def ep_15 : Nat := 0x4080000000000000000000000060000000a0000000000000000000001020000000000000104000005000000
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_4
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff
def s_16 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_16 : Nat := 0x170000005f
def ep_16 : Nat := 0x4800000000000000000000000000000000000000060000000a00000012000000000000001400000050
theorem epk_16 : ep_16 = edgePack 0xff000000ff g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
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
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc
def s_18 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_18 : Nat := 0x40c044c
def ep_18 : Nat := 0x40000000000008004800000000040c040800000000000000000000000004000440
theorem epk_18 : ep_18 = edgePack 0xcccccccc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f00000000
def s_19 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_19 : Nat := 0x107070700000000
def ep_19 : Nat := 0x600000000000006000000000000000000000000000001020202000000000104040400000000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00
def s_20 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_20 : Nat := 0x15001700
def ep_20 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400
theorem epk_20 : ep_20 = edgePack 0xff00ff00 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff0000000000
def s_21 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_21 : Nat := 0x1100170000000000
def ep_21 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_21 : ep_21 = edgePack 0xff00ff0000000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_7, s_7, 4, g_7)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_7
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff
def s_22 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_22 : Nat := 0x175f
def ep_22 : Nat := 0x48000000000000060a00000000000012000000000000001450
theorem epk_22 : ep_22 = edgePack 0xffff g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_5
theorem sub_22 : ∀ b ∈ bds_22, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff000000000000
def s_23 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_23 : Nat := 0x1117000000000000
def ep_23 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_23 : ep_23 = edgePack 0xffff000000000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x5555555555555555
def s_24 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_24 : Nat := 0x1115151515151555
def ep_24 : Nat := 0x400004000000400000000400004000000000040000404040404040011101010101010000000000000000000
theorem epk_24 : ep_24 = edgePack 0x5555555555555555 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 6, g_9)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_24 : ∀ b ∈ bds_24, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 6 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xcccccccccccccccc
def s_25 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_25 : Nat := 0x40404040c044c
def ep_25 : Nat := 0x40800480000040000000040000400000008004800040404040c040800000000000000000004040404000440
theorem epk_25 : ep_25 = edgePack 0xcccccccccccccccc g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 6, g_9), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_10
  · exact lb_11
  · exact lb_13
  · exact lb_14
  · exact lb_18
  · exact lb_0
  · exact lb_1
  · exact lb_3
theorem sub_25 : ∀ b ∈ bds_25, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504023e13e03e03831ce02d001 0x4a6274b5a9525294a50f498e929d244a42c0c5616d029584a40856a6ad3e526494b92912c4d807c40c9217342d485870a8e13442538489088f1a2d343a4861712161c24668478f56a729425a7a74a8e93204e2084b0f52171c2a384c908a5199d3f4a6674bd291ac3f7066b0bc411a41f3836705d209801f 12 4095 5 31 10 1023 15 32767
def f_25 : Nat → Nat × Nat := unpackForestF 0x282918ce03e10ccb42250884e3170842108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 11 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 11 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 11 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 11 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f0f0f0f0f0f0f
def s_26 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_26 : Nat := 0x1070707050f070f
def ep_26 : Nat := 0x4080008000006000000020000060000000a0008000000000000000001020202000002000104040405000400
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f0f0f0f0f g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15), (m_19, s_19, 5, g_19)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_15
  · exact lb_19
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_26 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 1 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff
def s_27 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_27 : Nat := 0x170017001f005f
def ep_27 : Nat := 0x800480000000000000040000000000000000000060006000e000a00120012001000000014001400100050
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_6, s_6, 4, g_6), (m_17, s_17, 5, g_17)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_16
  · exact lb_6
  · exact lb_17
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7500e94335c3aa0a170d221d282049093dd25a24714867508e95001f 7 127 3 7 10 1023 15 32767
def f_27 : Nat → Nat × Nat := unpackForestF 0x64f325dd728b86475222090c8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 9 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 9 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 9 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 9 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff00ff00ff00
def s_28 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_28 : Nat := 0x1100170015001700
def ep_28 : Nat := 0x400000000000600000002000000000000000000000006000400060011001200100012001100140015001400
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff00 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_20, s_20, 5, g_20), (m_5, s_5, 4, g_5), (m_21, s_21, 5, g_21)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_20
  · exact lb_5
  · exact lb_21
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7100e1c325052a07140d1c113838710d3dda5a34716867108e1d001f 7 127 3 7 10 1023 15 32767
def f_28 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 9 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 9 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 9 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 9 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff
def s_29 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_29 : Nat := 0x17170000175f
def ep_29 : Nat := 0x4800000000000000000000000000000048000006060000060a00001212000012000000141400001450
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_22, s_22, 5, g_22)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_16
  · exact lb_22
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff0000
def s_30 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_30 : Nat := 0x11170000151f0000
def ep_30 : Nat := 0x4080000000000000000000000060000000a000000060000040e000011120000101000001114000015100000
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff0000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_23, s_23, 5, g_23)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_15
  · exact lb_17
  · exact lb_23
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_30 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 1 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 1 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 1 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 1 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff
def s_31 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_31 : Nat := 0x151f175f
def ep_31 : Nat := 0x24000000000000a004800000000040e060a00000000101012000000000015101450
theorem epk_31 : ep_31 = edgePack 0xffffffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_5, s_5, 4, g_5), (m_3, s_3, 4, g_3)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_5
  · exact lb_3
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a42a408cc8c08c088288070c6e16e06a26a06a06436406404cc4a14a04a04a04a046246046046040340028c033001 0x1e488080a05ca90254a152740912812230e83e10074380d8281901c2a0384c2e074649e04030172b4184c80e950244a0488c340f8381d0c03603064070a80e130b81d0402828510102409044110481007054ad0113203a5426178402d078560e0a409128122301c2a0384c04074200a04b5c080a00c11014120201c0c2a409528089d0585e0a0b40e1580c290244a0488c070a80e130101dde69facd1f4527e424baf48f1890df51db5a376329eb251d109b9a12f1f24e3612c58218243b0d0560208c0e0d8001f 12 4095 5 31 10 1023 19 524287
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0300b4ed0b06c0b02a2a8291735c06c5b06c1b06c1835c5705c1705c1435012244501401003880e 0x7c48898491e8143b0285e288e0121b0204325e844b4fc959e1293a24a7248cdc579a8a3241364824c0e0a41c108381966090c0d7178ae2e0504c248a91614a28280404c4a08808108182113c4428c844b991af3135a5a6acb0d4959a5273464a2ac904f920970383e070728c0c81c18a0030 10 1023 4 15 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc798330660c831be30441881102204407c6f05d0ba0702e01a1340604c0180300600a10388600c018030003 0x3012226124be0516c0e311aed2355c24bb08965692ade251ba49b70916d0af5a14e9426c944981c2c838510703360122a92e54250a60a12c55240184d3449a4611c0c259a0460309069d1c8d630a33612eae8bd5916a922b51452a06bd3c935d124a72459c483308d650ab3512e0709c0e1264821038418a08104d7178ae40050 11 2047 5 31 11 2047 19 524287
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05642c0580b01602c0523a4148261cc098120a404809011863028f500a01402804c29050101000000000000 0x7f34e6e2358b45e8a35a893566d3458825e8625a85256822526d2453a12d811258002a048297e02804826048217a35c7915c7805073344761347503873350720506e0287c45e7b45a7745674452713566d34e7025a6f2566d2396c14d271454c1350484904841048392f15c5b1445b1463812e5734d6a3456925d682553224d67249662453c2415a1565a1463712e6504a03849640480384603841 11 2047 5 31 11 2047 20 1048575
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcb782f0545a81502a0502a014028050090920240480900f948b8c2180300600c01422044008004608000800 0xa04993e91098924a028038493257274a64e144930311c0526526cc245964992a91250944992404a991e510109601c188e02952d7685ad56b56ab6ab5497aa52ed424d824954e91a9922d2244a347d428f4f096cf12a9b24d344965c924902a91053200a23413018217a488fe0a21c143d35c73489084920c1437244 11 2047 5 31 10 1023 19 524287
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b0760d8bb0360625c4188310620b49682d025b480809001c2380684829000ca1801102004000400000 0xbc35cbb3502f15c0385cb30500845cb925c04a50b805c03850b635cb5350b415cb3150c245ea345dc735ec635dc535c77355c4352c325eaa25dc324ec2249ad242ab2418923a6f236bf15ebe15dbd15c2d155ba1526814d5c145b705e10059b2052b1051b0050ae25ca5234ac25c981249912473244a01289d1249602804824a223c9f1289c124950288f024a224aa5246a2244 11 2047 5 31 11 2047 20 1048575
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x94d9219209019008e18e08a26ee6e06c16c06c04d04a14814234203c33c03a13a01b0124120120085080080080080004 0xdd356dd3467c24de3249e0245822418b2395714ddf14550135048490484104839d805073244d835cd834e72235dd35edd34edc25d8625977255db25171235da15d521550485e04859d905204851d7050d5050cc45ea945d7c34dd4345d025acf259c3256a9251c3246ce2456915d5d1553214dd3145d20490e041ae244ac2547a35c2f15c08050732442612404028cb020d035ecf35dc2355a13528a34a70346ce256c22558624acd246cc23ea123d4212dca125c90290a021c115cbc150b905cb60507a35cc015cbb1500485cb5050c125cc0250b805cb4050 12 4095 5 31 11 2047 20 1048575
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xccc30 0xf4d3388a670840 4 15 2 3 10 1023 19 524287
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_7 (Nat.sub p 224)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0xdf493c253384206fa45df28a02d3f5da76ba5dd74a3ae5775c296c34ed70a002d1f542869345d228ba41240527e4b5ec96bb9295b252364a3ecb04192497241480a4bb06bd60d76c1ae58352b049d60927012e60250b02bd60576c0ae5db5cbb6a16054ae12e5c05cb00bd66d72cda85995cb32a16014ac028d80500148f5c97235ab5625c8d6ab1a97a352ec6a4d8d48d1a916952346a448d47d44912351ecfa4c9f4891a4aa70a64e1448d24d1a4966126cc2458d249269324d2249928932491a0aa3414c68288e2891c052341300a437e8bcfcd69f9ab3f25e87050fc969f92b4192483050fc949f892bf02a7f69cfc0a0051db645e6c8b4f0d71e0ae3c0506c8acea4d1d41c36452726a0e4141b1ab3625a6c4acdc0a1b11cb614d0146ec8d15912eb225564492c89159025320480129eb4d75692eafa445f050b49456926ad2455b070b453804a3ac048458bc8b1694d2e29a50530a08b159162922b5e4549a8a905351822a354b6808a55914212334e4646a8c519142000937354bc6a96901ae20050354ac7a910f4141aa523b0506a928d5231c048352bc6c100d4a30092f3309040d7881ad1735c2e2b85c14081ab103522069451160a228140402068c4c94080ab1012e20064425188497100300124e3c910701f0e036010962e0f8649e0b8361703a0210c38ad0a1440e0bc2211044120705a0e0ac1c148041581152020bc0416821ae04050020ac0811010120201c020a40407404118001f 8 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 228 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 192 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 192 224 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_7 : treeBlockF 224 228 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nj_31_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_6 (fun _ h1 h2 => treeBlockF_at nb_31_7 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_7
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff00000000
def s_32 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_32 : Nat := 0x1117171700000000
def ep_32 : Nat := 0x600000000000006000000000000000606060000000011121212000000001114141400000000
theorem epk_32 : ep_32 = edgePack 0xffffffff00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_21
  · exact lb_23
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def g_33 : Nat := 0x11171717151f175f
def ep_33 : Nat := 0x4080048000006000000024000060000000a004800060606040e060a11121212101012001114141415101450
theorem epk_33 : ep_33 = edgePack fullMask g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 8, g_25), (m_31, s_31, 8, g_31), (m_26, s_26, 7, g_26), (m_27, s_27, 7, g_27), (m_30, s_30, 7, g_30), (m_28, s_28, 7, g_28), (m_24, s_24, 7, g_24), (m_29, s_29, 6, g_29), (m_32, s_32, 6, g_32), (m_9, s_9, 6, g_9), (m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23), (m_0, s_0, 4, g_0), (m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_12, s_12, 5, g_12), (m_6, s_6, 4, g_6), (m_22, s_22, 5, g_22), (m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_10, s_10, 5, g_10), (m_7, s_7, 4, g_7), (m_11, s_11, 5, g_11), (m_20, s_20, 5, g_20), (m_14, s_14, 5, g_14), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_18, s_18, 5, g_18), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8), (m_5, s_5, 4, g_5)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_25
  · exact lb_31
  · exact lb_26
  · exact lb_27
  · exact lb_30
  · exact lb_28
  · exact lb_24
  · exact lb_29
  · exact lb_32
  · exact lb_9
  · exact lb_19
  · exact lb_21
  · exact lb_23
  · exact lb_0
  · exact lb_13
  · exact lb_16
  · exact lb_12
  · exact lb_6
  · exact lb_22
  · exact lb_15
  · exact lb_17
  · exact lb_10
  · exact lb_7
  · exact lb_11
  · exact lb_20
  · exact lb_14
  · exact lb_2
  · exact lb_1
  · exact lb_18
  · exact lb_3
  · exact lb_4
  · exact lb_8
  · exact lb_5
theorem sub_33 : ∀ b ∈ bds_33, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x87a02170f85a061680858060e8f7d2d1e99676485bcb966f0986aa5c0b5583055a0d56014fcb92534418f8e04c2ed28b9042e400af9329e4088be1b2e050390dcc81642002ac0001 0xab6e0156da068d680f9ab00ab4e03c69a00e8f402d1c803a3500b4620124e40542d00a83a00907002a088035aa004838038adc06cdb8035b5006b660346c402ad54055a700eb4d00747a0168e401d1a805a3100927202a0880240902256f040ace02b1ac0563180ac5b0156de02adb8055b5806b6a0156ce01ad98055b181d3620156b6064d68055ab80ab5600f69e01ed3803da680fa6f0174d603e99c05d3180ba5b01f4ae02a93c0552180aa3f00747a02a8ec02d1c80aa3700746a02a8cc02d1880796f0092d601e59c024b180495b00f2ae01e53c03ca680794500f25e0124ac03c938049230150b402a08802409007d6e00fada03b1740762a80ab690156c202ad64055a880ba6d0174ca00e97402d2c803a5500b4a201e5b403cb280795d0092b201e554024a880884a01104403b17c0762d80ec5701d8a602ad6c055a980ab4b01568602e97c05d2d80ba570174a602e93c05d2580ba4701748602a8fc0551980795f0092b601e55c024a980794f00929601e51c0249980792f00925601e49c0249180884a011044012048076b780ed670158d602b18c0562d80bb6f0176d602ed9c05db180bb5b0176ae02ad3c055a1807a6f0094d601e99c02531804a5b00f4ae01290c03d1f804a3b00f46e0128cc044ad00893200924401e1bc0b83700786b00d0d401e19c0343300786300f0c401e17403c2d80785a00f0ae03a15803c2a81605400f09e02a13803c2680783f00b07c01e0ec01c1d00783700706c01e0cc02c1900782700f04c01e09403c0e86956f0c8ace02b1bc3123580ac670b68c615d16c0562b80fb6f0176d603ed9c05db180bb5b01f6ae03ed3c055a580ab4701768601e9bc02535807a670094c601296c03d2b807a4f0ac49c01292c03d23804a430a248401e8fc0251d85023a00f46e13c8d80251984e15a0982640124882583783406e00f0d601a1a81983380686600f0c60c418803c2d82f05a01d0ae08c1580542781804e00f09602a11c03c2181504201707e0160f803c1d80383a01706e00e0d803c1980583200903a01b5d8036b3009c6901b8c203716401db6805b690076ca016d8402536804a690094ca01298406d27004a420094740768d806ca100492a0130fc0121e80343b0048720130dc0121b40943600486a0090d20121a004c330048650130c80121880243080486001b09c01210802c1f00383a00706c0120c80240e806d7e00dadc01b1e406e38803b7d00b6f200edd402db8806a7e0094fa0469f00253c804a750094e40129c40253800da4e0094840128e80ed1b00d94200925401a1f80243e81287c0090f40121e40243c0068760090ea01a1d0024390048710090e001a1b8024350068660090c40361380242100583e00707400e0d80241900481d00dafc01b5c804eb5009d6600d8d40271980562f006c5d00769a016d2401da2805b410154bc01294802526804a4900948a0129040251d01aa360132d402a5480249500687e0090f401a1d80243900486a0130cc02a1780242900684e00909a01a1300242500484900909001a118024228128440090840121040242000583e00707400e0d80241900481d0156f8020d70025a6004b4c00daf401b5d806e3500dc6600d8bc01b17401da6805b4900768a016d040552f004a5200949a01292402522804a4100947406a8d8054b500a9520092540241f80243d0068760090e40121a806c3300a85e0090a40401380242681284c0090940121240242400f04600908a04a110024210048410090800160f801c1d00383600906401207406eb780dd670158d602b18c0562d80db6f00f6d6036d9c03db1807b5b01b6ae012d3c025a7004b4d01f4de02e9ac07d3380ba630174b603695c0552780aa4300f47e00e8f405d1d80da3700746a01e8cc054ad00a94200f2640121bc0943700486b0090ce01218c0243100485b0090b401215c06c2b00484300906e0360d80241a80482f00b05c0120ac024138048230090440120740eeb781dd670158de06b1ac0563381ac6301b8b602b15c01db7803b6b0076ce00ed8c01dad803b5700769e00ed3801da5803b4700768606ad0801d37803a6b0074ce00e98c01d2d80ba5a0074ae00e95801d27803a4b00748e00e90c01d1f803a3e00747a02e56805ca100486f0250dc0121ac024338048630090c401216c0242d0048570250ac01213c0242580484700908600e0fc01c1f00483d00705e00e0b801c1580382900704600e0880241080481d0158de0271ac04e3380ac630176de026dac04db380bb6301569e02ad2c055a380ab430094de0129ac02533804a6300949e02a93802525804a470094860129080251f804a3b0094740128dc05d1b004a330112de0225ac044b380896301129e02a538044a58089470112860225080449f80893b01126e0224cc0249780492d0092560124a80249380492601124a0121bc0ec3700486b0090d401219c034330048630090c40121540202a00484f01509c01212c024238048430090840120fc02c1f00483b0070740120dc01c1b00483300906401207c0440f00481d01bade03759c0563580ac630158b602edbc05db580bb670176c602ed6c05dab80ab4f0156860129bc02535804a670094c601296c0252b804a4f01549c01290c02521004a3f0094760128e80251b80ba360094660225bc044b58089670112c602256c044ad00895701b2ac0224fc0449d8089370112660124bc0249680492b00925401249c024930089250092460121bc0303700486b0090ce01218c0243100485b0090b401215c06c2b00484f00909a0121140242180483f00b07c0120ec0241b80483300906401207c0240e80481700902a01204c0363a0084680096d0012d800563700846201b8b402b158025b7004b6201b6b4036d58055a7012b4d00747a0168e401d1a805a3100927a0124e40249a8049310150b40135b8026b680dc5d01b8aa01696402d288049690092c202a4f80249900492a01724c0221740442a80884a01b08c0135bc026b7004d6d0138de01b19c0962f812c5d0258ae077154055b7806b6b00d6ce024d8c055af812b5b00e6b202ad5c095a9812b5101b69602ad1c08d37806a6b00d4ce02e98c08d2f803a5d0174b601696408d2b803a550174a601694405d25811a4702347e02a8ec0551b80ba330092d60125a4024b38049630092c201255c024aa80494b00928e0124fc0949f00493b00926e0124cc0249900492f0092560124a8024938129260092460761280301900dc5f0138b602715c06e2980ab5f0136b6026d5c055a980ab4f01569602ad1c055a180ba5f0134b602695c05d2980ba4f01749602e91c05d2180aa3f01547602a8dc0551980495f0092b601255c024a980493f01527c0124ec0249b8049330092640124bc0249580492a00924e02e4980249180885f0110b602215c0442980883f0110760220dc0441980882f01105602209c0441180481f00903a01205c0440a80dd6f025adc0275ac036b5009d6700dacc03758c06eb1004c5e0156de026dac04db380db630156be036d6c06dac80ab5701b6a6036d4408d37809a6b0134ce02e98c06d2f803a5d0174b601696406d2b803a550174a601694408d2280da3f01547602a8dc05d1980496f0092d601259c024b180494900927e0364f80249d8049370092660124c80249780492b00925401249c0949300492301b0b401012006c1900481a01bade03759c0563580ac630158b602adbc055b700ab6b00d6d402ad9c035b300ab630256c402ad6c06dad00ab570156ac012d3c025a7004b4d0234de02e9ac08d3380ba630174b603695c0552780aa4301547e00e8f40551d805a3901546e00e8d405519805a310092de0125ac024b38049630092b601255c024a48049430092820124bc0249580492700924602a16809ab78125670158de0451ac0563380e46301b8b602b15c08db780bb6b0236ce02ed8c05dad811b5702369e02ad2c055a380bb430094de0129ac02533804a630094b601295c0252780d24e00949601291c02521804a4200947e0128ec0251d004a3701846c0128cc058ad00a1420092540121bc0283700486b0090d401219c034330048630090c401216c0242d0048570060ac01213c0102700484b00908e01210c0242100483f00b07c0120ec01c1d00483700706c0120cc0241900481de5c8bfc4115f859aff0435bdf66af990d4f0d9a5e10347be24bf7a496ef212bdcd253b764975dc91eae11fd4923ba3c46f2a08ce450afc8415b9022af1ac54e2e0a5c4b14787627f0944ee0709bbc113373225ed884ad43093a751234e40b698814d2b8259f604a2ec08c5900ec888198e602b0d404605006c0080980003f 18 262143 7 127 11 2047 23 8388607
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fc2c643632011881884841c4dfd22f317770538665857cae29530821508f32e5d392e8017400ab1e4b9425c012a088e0e470023800fe3c477006ba020280e04010c0001 0x808d036db1f9b40db64346c01f5b83eb68ec5d1d8aa1e954251f04a3d0b2b2165441c9683925150942a049e0b607d6e0fada9d175da2a85a590b4a2125b424b28495d092aa1e4f8249e8392a0724c2a128541107d6e0fada6f174de2a83a59074a20e8f85d190396d072ca0e5741caa9693e072640e4981c928b84a070440e0683eb707d6d1d8ba3b1541d2c83a3e354640e5641ca88b94a0728c0e4b81c968b84a070440e049b00807d6e0fada2ad6455a883a5d0b4b20e9542d288796d0f2ca12564549f0a932172542e498442e88859110aa121442c17058221103a220543e2f07c5d1d69a3ad141c970a9220b0743a0d81c0f0581d0fadc1f5b4de2e9bc55156b22ad441d2e83a551547c168c83cb6879651527c2a4c82c968392a0724c1e495b0920585d0b0aa16128dc230581d0b02a1f5bc3eb707d6d138de1b19e522fac45d928af1d15455b786b6b0d6cf18d8c55afc535b846b22ad5e09a99d3517c6962ad1c7d3786a6b0d4ce2e98c7d2f83a5d174b6169647d2b83a55174a6169445d258fa471f47e2a8ec551b8ba330f2de1e5b424b5869670f2ca1256c24ac8494b0f28e1e4fde89f0493b0f26e124cdd0990792f09256e44a83c93b812609246dc129a81106e7e0dcfa275f436ba86c79158e20edf42dbc83b750b6e2129c43d3686a650f49c2a9085d1d07a36112b4224c824910687e0f0fac81f034370686a0d0d21a1a03431078610f0c01e1684c2b0a84e0f0942a1183c210b83e0f0742e0d83c190481d138ba2715455ac8ab51074ba169641d2a85a510d2ca125643c9f0a932172541e49844250882213ade1b59c563786c6b0d8ce2b18c562d8ac57176de1adac35b38bb63176b62ed5c55a78ab4b1568e2ad0c253586a67094c61296c3d2b87a4f0f49c1292c3d2384a43154841e8fc251d8ba3a0f46e1e8d825198895a112641e1bd90370786d0f0b61e1683c2b8e8560f09e2a1383c25878470f0861e1083c1f8583e0f07a160f03c1d8383a0f06e0e0d83c1a838340f066160c83c13878260f04a1e0743eb707d6d136d22ad8455ac8ab51174da269941d2e85a59074aa169443cb6879650f2ba125643caa849510f27c2a4c85c9507926110442b1bc4e3589c67158c62edbc4db589b67176c62ad3c55a58ab47156861e9bc253587a67094c61e93c3d2704a4b0f48e1290c552107a3f094762e8e83d1b87a3609466224c824910786f600dc1e1ac3435078670d0cc1e18c3c31078550f09e2a1383c25878470f0861e1083c1f8583e0f0760e0e83c1b838360f066160c83c13878260f04a1e0744eb70ed6d5c8acb4d64d1a883a5d0b4b20e9542d28849591d27c9c4c8dc950e926370441b1a84e3486c661d8c21b1683e2c86c580d8ac1f144e1a48eb410f2ba1e554749f26132372543a49824251b822090241f140442c0eb6c346d0a8d9075b029354150b0220e13ab70ed624c8dc1f1782d2c85a51092aa125143c9f0493d072540e498242d0a848150443b17c4e2d89c571d8a62ad7c4dad89b57156a62ad3c55a58ab47156862e97c4d2d89a57174a62e93c5d258ba47174862a8fc551d8aa37154661e57c24ad87957092a61e4fc549f0493b0f26e124cc54990792f092562e4a83c938b926092462217c442d88857110a6220fc441d8883711066220bc441588827110461207c440e878171102a3b5bd62b709d6b0dad42759c36b30ed631dac4ad1b83e2f0ab6f136d626d9d41b18ab5f1d6b664d6455ab8eb531d6a22ad147d3789a6b134ce2e98c752f83a5d174b616964752b83a55174a6169447d1f8aa3b1546e2e8cc3cb78496b0f2ce1258c3ca28793f1d27c124ec3c9b849334a2641e4bc24959b92a0f24e3a49824918485a480906e08824090ab6c136d026d90d1b01c358090702adf035bc06b74426e01e5f024b808858 17 131071 7 127 11 2047 19 524287
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa840d4202912130b097c14be025a0b172c7ed9bf00df800fc007d02382cd847aa2bf3e66184dc64bc1da90e4106c0c350210150702034081a000d00018a0041002000002 0x3da606b6a0d6cd74d6951ab06b4e0d6840e8f42d1c83a350b4622a53854a104931352546a498542d06d7a0daed611ab023306c5e0d8ba0ed342da483b450b6822a978552907a4d094921e91425209aa3a3546c2a5a854a508948152641248a303f0687a0d0ec2a1c8543528066150bc2a14af8270a84d3a0982a1283c2487848bc08c2a116e0220a8420f0821e1002c1f0383a0706c160c8240e9c04c1b08822520d02607848b20881e102d33f09d7a13aec371f8363d06c76b08e40ed342da483b450b6822a978552907a4d094921e91425208da3a1d46c2a4c824913e07e0d0f41a1d854390a85e150a43613854269904c150941e1243c240d8461508a361105421078410f080160f81c1d038360b0641207476b78ed67158d62b18c562d87b6f0f6d61ed9c3db187b5b0f6ae12d3c25a704b4d1f4de2e9ac7d338ba63174b63a95c55278aa430f47e0e8f43d1d87a370746a1e8cc54ad0793a152441e1bde8370786b0f0ce1e18c3c310785b0f0b41e15c742b0784f0f09a1e1143c178582e0f0561e09c3c11858220903a9c1b03c3026054a84f8129c2983e07870aaadf4959c56358ac63158b63edbc5db58fb67176c62ed6c7dab8ab4f15686129bc253584a67094c61296c252b84a4f0f49c12934251f84a3b07474128dc1d1b04a33152b42a4c85437ba06e0f0d62a19c3c318a8620f0b62a168542ba50560f0862a0fc2c1f0783b1506e1e0cc2c19048270904c2a094240e9bd6f37ace2b1bcd6358ac67358c63716c562b83b6f076d60ed9c1db183b5b076ae0ed3c1da703b4b0768e0ed0c5da103a6f074d60e99c1d3183a5b074ae0e93cb52703a4b0748e0e90c1d2103a370746c0e8d45cad03932072542e1bdc8370786b170ce1e18c5c310785b170b42e15cdc2b0a84f0f0962a11c3c218383f0707c0e0ec1c19838320704e0e0985c128481d1dade3b59c56379ac6b158ce6b18c762d8ac57076de0edac1db383b63076b60ed5c1da783b4e076960ed1c1da19ab42074de0e9ac1d3383a63074b62e9681d2b83a560749e0e92c1d2383a430747e0e8f81d1e8b95a072640e48a68900786f700dc1e1ac3c33878630f0c41e16c3c2d078571d0ac1e13c3c25878470f0860e0cc1c190382f0705c1e0b41c1383825070460e088240e8ac6f138d62719c56318bb6f136d626d9c5db18ab4f156962ad1c55a187a6f094d61e99c253187a4f1549c1292c3d2384a43154841e8fc251d8ba3a0f46e2e8d825198896f6e2dc1e5ac34b5089670d2cc1e58c44b108955482a82253c54a70794b1128e1e50c44a10893f0b27c1e4ec1c9d089370726c1e4cc2c990886f110d62219c44318884f110962211c44218883f0b07c220ec441b888330b064120bc24170882d0f04e220942411848220903612068240c8ec5f1d8ae2ad7c55ad8ab57156a62ad2c55a383a5f074b60e95c1d2983a4b0748e0e8fc1d1f03a3b0746e0e8cc55190795f6c2bc1e56c3cab879530f2a41e52c3ca5079471d28c1e4fc3c9d879370f2660e48c2c2f8585b0b0ae1614c2c258584a0b08e3a1182c1f8583b0b06e160cc1c178382e0b05a1206c240d038170702c0e04cdeb79bd67158de2b1ac56338ac63158b62b15c1db785b6b076ce16d8c2dad83b570769e2ad382da583b470b68616d083d3784a6b0f4ce1298c252d87a570f49e2a938252587a47094862a9082d1f85a3d074760e8e81d1b83a360f46b348d025198896f6a2dc1e5ac44b387963112c41e56c44ad08957372ac2253c54a70794b1128e1e50c44a10593f0b27a0e4ec1c9d039370726c224d42c998586f0b0d61619c2c318585b0b0b41615cdc2b0584f0b0961611c2c218482f0905c160b42c15858270b04a1208c24110381f0703a1206c240d058170902c0e0541c0a058130fcfc1f9f476b68ed65158d22b1841db685b69076ca16d843d3e87a75094d21e93855210ba3a0f46c225684499049220d0f41e1e43c3c068760f0e41e1c43c38068660d0ca1a1903c2d0e8561509c1e1285423078421707c1e0e85c1b078320903a3b5f172322e45c0f2f8125c0441c07d695c8dc27179f9b4c8361074da169a41d3285a611d2dc1e5b424b487965132c41258424b00e93e762646e4a874931b822888d01eda055b008838158d879180563744462808b42b1583db707b627e6b50cd5855a71e34d0747a168e41d1a85a310f27a124e43c9a84931150b42a088f2340ac64156f8120e0249c07934 17 131071 7 127 11 2047 19 524287
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8000bfe05ff00ff017d053b6659e7acc06660031e258f00c78060c6304058200c10060802e8394166813f2fa2124b09200458722808f8384f5a1f11039801a0405100005 0x7c05c7c35c078347c45e7b4520a92e059220784d0784504839048310581d0c8158056e7f5627e46e05c5e05a490aa3e05a3204959049510c9450592d0c9257d06e088620885d0385a17856088550d854088457a0440382a038260881a0c816a056f9d56e09d6b06d6a09d6706d669c563985629646e05c5e0ab6f09b6b09b67913630ab5f9035b6d3590ab578f3538a3510ab4503a6f05a6b03a6705a6305a4903a3f8623e05a3b03a3705a3305a321196f0996b099670c9631195f0795d0c95b0495911957079550c95304951119451193f0a93b0a9370c9330592f0592d0392b039271d92505923850620385a81048790320382a1b81a0ab6c09b6809b646f36071358088600ab7c06b7806b747637003a7c05a701197c0c970088700ab6e0ab6d6f35a743560ab4e7334d03a350793d0493907935049310a85a06b547156e7036e06b6a06b666f3620ab550ab4e6e34d03a350793d0493907935049310a8627756f755670ac6b0ac630ac5b0ab6f0ab6e0ab6b06b6a0ab6706b660ab63723620ab5b6d35a0ab570ab5605b4f05b4e05b4d03a6f05a6b03a6705a6305a5b03a5705a4905a4305a411196f0c96b119670c9630c95b119570a94f0a9430a93f0793d0a93b049390a937079350a933049310592f0392b03927059230a8620a85a0ed6f0ed670ac6f1ec6b0ac671ec630ec5b0ac5703b6f05b6b03b6705b6305b5b03b5703b4f05b4b03b4705b4307a6f07a6e07a6b06a6a07a6706a6607a630ca6207a5b0ca5a07a5707a5607a4f07a4e07a4b07a4707a430ca4203a3b03a3a0796f0796e0496b07967049630c9620495b0c95a07957079560794f0494b0a94a0794707946049430593f0593e0393b04933059320592f0592e0592d0c85ae556fe05670ac6fde46b0ac67d7463cf45b0ac5703b6f05b6b03b6705b6305b5b03b5703b4fcb34e05b4b03b4705b4305b4211a6f0ca6b11a670ca630ca5b11a5711a4f0aa4b0aa470ca4305a3f05a3d03a3b03a37ca23505a33c8162c615ab91420393a4c12a0586fa206e0586b0586a058670686605863058620585b0585a05857780560584f6c04e0584b0584705843058420582f0482e0582b0582a058276b02605823048220381d06d7606d6609c69584615a45903b6d05b6903b6505b6107a6d04a6907a6504a610ea4e552421ba3a0ea361b932049220987e0687a06876098720986e0e86d2c06c0986a07869078680986609865098640986207861078600e8552b0542204e0e8420583e0383a03836058320481d07a4c04a40089482104c0784868044078400493806d6906c5e663692136103a6d05a6903a6505a61049690e93e531321b92a0e9261b82206d7e06d6e06c796747103b7d05b7903b7505b7106a7e07a7d07a7c04a7906a7506a7204a7104a700ea4e522421ba3a0ea361b932049220687e0e87d6507c0687a06879068780687606875068740687207871078700686e0686a06866068622004e0e8420583e0383a03836058320481d06b6e06b6209b5a09b560ab4e0ab4203a3d05a3903a3505a310a94e0a942049311a92a1a9260985a0a82206d7e06d7209d6a09d6606c6a09c660ac5e06c5d03b4d05b4903b4505b410aa5e0aa5206a4d04a4907a4504a411aa3a1aa360996a0a932049220687e0687a06876068720986a098660a85e0a8520684e0684d0684c0684a0784907848068460a845630440684206841068400583e0383a03836058320481d0485807a6c04a60089686106c078682a06407860290540ab7c4435c07b4c0a84804838 17 131071 7 127 11 2047 20 1048575
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0374dd523540d503540c543140ab6aac0ab029c4a60670a9716446910240190022c57949e407805dc1644d1dd47011423d2007c0100001 0x9d6e9b56d9f4569e3596f35103a558923e05a320795d049590795504951800329b67c09e749757c06c6c05c5805a48830580884809c6e9b46d09b69953619a3498b34105a4a05a498823e05a320794d0494907945049419904a7f03206c6a09c6906c669746105c5a05c5905c5806c5605c51713498e34105a5905a518723e05a320f95d099550592d1d9250986209852088500384a7e0320382a1b81a06b500795c049500385005c5006e78956708d4609436c6f368933648b360923540a858088300ac6c6e4600ab540a858038306e4680ac640ac5405b540a8580883806b4405b5405a380493807934088388e56e0ac6e8d4628c36e06b6a06b668b36205b5505b540ab4e6e34d05a390793d0493907935049310a8620a83a10a44088508956e885628746e05c5e03a5503a4505a3e03a3d04959049510f9450392d0e9250a8620385a0a8480a832038220a81a06d6a06d6609c6e05c5e0ab590ab510ab4505a490aa3e05a320c9450592d0c9250885d0385a09856088550985408849088480a83e088320582d0382a0382608825038240881a0c81609d6405a4808c5e08c5d0a92e059220784d078450581d0c8158445f09c5b09c57834530ab5f09b5b09b570ab530ab4f0ab4b0ab470ab4303a5f05a5b03a5705a5303a3f0aa3e05a3b03a3705a3305a320c95f0995b099570c9530c94f0c94b0c9470c9430a93f0a93b0a9370a9330592f0592d0392b039270c925059230885f8205e0885b0885708853088520883f0883b08837088330582f0582d03827088250881f0881b0881a088170c816088130d844 14 16383 6 63 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9381910591008f8383195c4e5c005b025a815a80529051034f044f004f00449543034300428141033c893c80358e2b152a812a802a012210033e030000060000 0x7c04408c5403a44079447b0541784408c600c960bc06cbe56ebd562bb46608c5e0ab4903a5d03a5503a450aa3e05a320795d079550c9490592d0c925a406e058620585d0d856058550d854058457a0440481e04812c556fc15670ac6b0ac630ac5b03b6f05b6b03b6705b6305b5b03b5703b4f0ab4e05b4305b420ca6f0ca6b0ca670ca630ca5b0ca570aa4f0aa4305a3f05a3d03a3b03a370ca3505a330896fbf16e0896b0896708963089620895b0895a08957ba1560593f0593d0393b0393a039370393608935059330892f0892b0892a089270c926089230586fa306e0586b0586705863058620585b0585a05857790560584f0584d05845058430582f0482e0582b0582705823048220381f0381d058170381505813b857c9f4649f45c05d699f46e09c5eab369b536103a6d05a6903a6505a61a923e05a320796d049690796504961a6032b146805b6805b600ac7c0ac6c7346005b7c0ac6eb1462ad45a0ac5605b6e05b6d05b6c05b62ab35ab03560ab4e7334d03a3d05a3903a3505a310793d0493907935049310a85a734680ac640ab7c05d6405b6c049380793409c74ad468ac37c06b740db6cab3680db646f3600883005d6e05d6d8945da945503a6d03a6503a5d03a5505a3e03a3d04959049510a84a0a83205d6e05d6d0ab6d09b650ab590ab5105a6905a6103a550aa3e05a320795d0495907955049510885d0885908855038510a83e08832a5044a535405d6e05d6d8045da645505a6905a610aa3e05a3204959049510886d088650885d088550884aa404605d6f05d6e05d6d09c6f06c67b745f9d45db6457b44550ab6f0ab6d06b6b06b670ab65b33630ab5fb235baf3590ab57ae35372351aa34b0ab4705a6b05a6903a6705a6305a6103a5703a5505a4b03a4703a3fa823e05a3b03a3705a3305a321196f0696b069670c9631195f0795d0c95b0495911957079550c953049510c94b119471193f0a93b0a9370c9330592f0392b0392705923a704aa303209d789b57006d64a14640386084048 16 65535 7 127 11 2047 20 1048575
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x87da43e0217110a038441c2005fa2ce432718138c01bd12de016dc2b6e01b406c230600230001790ea1b63fe21d2588db83c940a28846142300118008808302816040016 0x6d7e06d7209d6a09d6606c6a09c660ac5e06c5d0ab5e05b5203b4d05b4903b4505b4106a4d04a490fa4504a4105a3d1ea35069720996a0a9520694a089480393a0a92a0687e0587a06876058720586a098660a85e058520684e0584d0684c0584a05849058480684605845df0440584205841058400482e0582a1e826048220381d03b6c05b6008960dd06c058689306405860920540ab7cb135c05b4c05b4c038400a8300883005b6a05b66d935a9335606b4e05b420aa4e05a4203a3d0793d0493907935049310592d1e9250a8620a85a0a8420a832038300382a0a81a06d7a06d76d246adc46606c5e06c5d0ab5e05b5203b4d05b4903b4505b410fa4d04a490fa4504a4105a3d1ea350a9720a96a0a9520a942089400393a0a92ab307e0587a06876058720586a910660a85e05852db04e0584d7204c0584a0584905848da04605845d80440584205841058400482e0582a1e826048220381d7104c0d84405b6803b6408968ac07c068740d86c05868d50640586003830089406f04c05848d3044058400ab64d135c05b4cd667e09d7a09d76d447e06c7a06c76d24720ab5e05b5203b4d05b4903b4505b410fa4d04a490fa4504a4105a3d1da350a9720a9520a942089400393a0a92aaa07e0587a06876058720a85e05852d004e0584d6d04c0584a05849058480d846058450d8440584205841058400482e0582a0e826048220381d089608906c058608705410b7c03b700fa7c0ca7008970cd07c05870ce56fcc5670ac6b0ac630ac5b03b6f03b6b03b6703b6303b5b03b5703b4f05b4e03b4d0fa6f0ca6b0fa670ca630ca5b0fa570aa4f0aa4303a3f03a3d03a3b03a3710a3503a330a9620a95a0a942039320a92a0586fa806e0586b0586705863058620585b0585a0585786056058430383703836058350582f0482e0582b0582705823048220381d1dd6f1dd670ac6f1ec6b0ac671ec631dc5b0ac5703b6f03b6b03b6703b6303b5b03b5703b4f03b4e03b4b03b4703b431eb4207a6f11a6e04a6b07a6704a630ca6204a5b0ca5a07a5711a5607a4f04a4b0aa4a07a470aa4604a4303a3f03a3e05a3d0c9620c95a0c9420393a0792a4d1280586f0586b05867058630585b0585a058571d8560584f0584b05847058430383f0383e0583d0482f0482e0582b058290482304822058210381d09c6e08c5e0ab590ab510ab4503a5d03a550aa3e05a320795d079550592d0c9250586a068660585d0585a0985605855098540a83e0583209d6f06d670ac6f06c6b06c670ac630ac5b0ac5703b6f05b6b03b6705b6305b5b03b5703b4f0ab4e05b4b03b4705b4305b420ca6f06a6b06a670ca630ca5b0ca570aa4f0aa4b0aa470aa4305a3f05a3d03a3b03a370ca3505a330895b0895a08957c91560894f0a94e0894b0894708943089420593f0593d0393b0393a03937039360893503934059330892f0892b0892a089270c926089230586f0586d0586b0586a058670686605865058630585b0585a05857850560584f0a84e0584b0584705843058420582f0582b05827058230381f0381d0581b0581a058170681603815038140581308d6e08d6d0ab590ab5103a5d03a550aa3e05a320795d079550592d0c9250586a068661c8560585505845820440a83e058320ac6f09c6b09c670ac6303b6f05b6b03b6705b6303b4f0ab4e05b4b03b4705b4305b420ca6f09a6b09a670ca630aa4f0aa4b0aa470aa4305a3f05a3d03a3b03a370ca3505a330896fc716e0896b0896708963089620894f0a94e0894b0894708943089420593f0593d0393b0393a039370393608935039340892f0892b0892a089270c926089230586fa706e0586b0586a0586706866058630586205855810540584f0a84e0584b0584705843058420582f0482e0582b0582a058270c82605823048220381f0381e0381dbe16c089608006c058607e054bc044c447003b7c05b7011a7c0ca70c317c08970bb154c207c0587003a6c0796c08d6e08d6dbe45dc04550ab690ab6103a6d03a6503a5d03a550aa3e05a320795d079550592d0c9250586d058650585d058550584a7d046 17 131071 7 127 11 2047 20 1048575
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41ad2ee64d95260192c0c6e52330919808cc043e521f010e828602c0a4dc978e3827003b10e1516ea6845300a86251066693e24608c2c05d08298a1401888300f6a000f 0x10356f802b382b1ac158c60ac5b02db7816dac0b6ce05b6302dad816d5c0769e03b4e01da683e9bc194d60fa670653183296c1f4ae0aa4f055218168fc0b47a05a3b02d1d0168dc0b46c0fa357f91a0168cc152b40386f0c43700e1ac070ce0386301c3100e16c070b4038570c42b00e10c0706e0583601c1a80e0bc0905c0382b01c1380e08c070440381d0deb786f59c158de1ac6b0563386b18c358b60ac5702db7816dac0b6ce05b6302dad816d5c0b69e14b4e02da5816d1c0b68605b4203d378129ac0f4ce04a630252d81e95c0f49e0fa4e0252581e91c094860ca4201d1b80e8d80746a0b95a01c3780e1ac070ce0386301c2d80e168070ae1885601c2780e12c0708e0384301c1b8160d80706a0382f0241700e0ac070460382201c0e82b1bc138d609c670563180edbc076d603b6701db180ed3c0769c03b4b01da380ed0c156840ca6f04d3582699c194c60aa4f0552582a91c1548603a3f05d1e80e8ec0746e03a3501d1980e5bde22dc0396b01cb500e59c0d2cc0396301cb100e555da2a80394f054a700e52c0728e0394301ca100e4bc0925c0392b01c9500e49c1924c0392301c910221bc110d6088670443182213c11096088470442180e0fc0707c0883d01c1b80e0d40706603832044178220ac1104e0882301c0d80e0680b0320883803cb600f5a4318dc09c5e799b4becd84074da03a6901d3280e9840747c18a320dcb701e5b40f2d80496903cb2be8588092c20496001c113dd1a0076d003b600441c02b1b9ee8c4f445a0562b00edb8076c4f335a7b1ab02ad383169a03a3d01d1c80e8d4074620793d0249c81e4d4092620a85a01c110124e00f268f446806db63ccda01b6c818b6001eb700f5b4156b20ab5101d3680e994074b203a3e0551901e574092b207955024a8822174110b20885502c2880e0b80704403d6f01eb700f5b4138de06c670c62f863174318aef9455055b781adac0d6cef8363055af862d6dea6b20ab570c5a9862d45e46960ab4701d3780e9b4074d603a6701d3280e96c074b203a4b01d2380e8fc0747c03a3b01d1b80e8cc314640f96f034b581a59c192c60f95f03cae83256c092b20f95703caa83254c092a20c94b07ca383e4fc152760a9370649980e4bc072560392701c91bc41280704403c500442c05edb0316d018b640bdb03bcd50150b0088380be2f82716c138ae17c53055af826d6c136ae0ab53055a782ad2c1568e0ab4301d2f80e96c074ae03a5301d1f80e8f80747603a3701d1982a8c8192be0995b04cab83254c1929e0c94b064a383250c1527e0a93b0549b82a4cc0725e0b92d01c9580e49c0724a039230442f82216c110ae088530441f8220ec1106e0883301c178220b40704e038250440f82206c1102e088130beb78635b813ad606d6a04eb381b5982fac617d6201e2f02adbc136d609b67771b182ad7c2f6b618b59055ab85ed4c2f6a203a6f01d3580e99c074c603a4501d1f80e8f80747603a3701d198628c81f2de0996b04cb383258c1f2be0795d064ad8125641f2ae07955064a98125441f27e0a93b0549b8324cc0725e1892d01c9580e49c0724a0392302c2d3b4120070440ab6c04db4026d90316c003b447523802adf00d6f006b740c5b800e9f00b4e00f97c064b83ad5bdd2ace0ac6b0563182b16c156de0ab6e055b581ada8156ce06b66055b1862d88156b618b5a055ab82ad580769e03b4e01da680e9bc074d603a6701d3180e96c074ae03a4f01d2680e9141f2de0c96b07cb383258c192b60f957054a782a50c1527e0793d0549d8124e41526e07935054998124c40725e0392b01c9380e48c150b403822076b783b59c158de1ec6b0563387b18c1d8b60ac5701db780edac076ce03b6301dad80ed5c0769e03b4b01da380ed0c0f4de07a6e03d3581a9a80f4ce06a6603d318329880f4b60ca5a03d2b81e9580f49e07a4e03d2581e91c0f4860ca4201d1980e8c80f2de0496b064b501e59c0f2cc04963024ad81e55c0f29e0794e024a581e51c092860c94201c9d80e4e80726e0393601c9980e4bc0725c0392d0642d00e0ca20adf0e56705637c351ac158cf094638222d82b15c076de03b6b01db380ed8c076b603b5701da780ed380769603b4701da1bf8d081f4de0ca6b07d3383298c194b60fa5707d2782a92c1548e0ca4301d1fbf48f40747603a3701d1a80e8cdf82b40393201c37bc01b8070d60386a01c3381a198070c60386201c2d80e168070aeec05601c27ba0138070960384701c2180e1080705e0482e01c1580e0a80704ee702601c1180e0880703a06d76036b30271a5a48c2d645901db6816da4076ca05b61671a7016d081f4da04a6904d328129840b47a1da3504cb9026588112c0c514201c9d06e4a8130fc0587a0343b0161c8130dc0586d4e8360161a80b0d20586804c33016194130c80586202c308161800b0aa960543b8270161080905c0582a074130120880703a05b4003c9e0124c00706005b5001da6016d01882a00894002c281d81300b090e404402c20016db0092700793402eb481b179c46d27636101d32b348f80b4640796d024b481e594092c2c2032036bf01b5b80d8f2e3471035bf00edf4076f805b7901dba816dc80b6e205b70661a7016d080d4fc0fa7d08d3e0129e40d4ea06a72025388329c00b47a1da35034b90225c00d2c4c114201c9d06e4a80d0fc0587d7083e0161e80b0f2058780343b0161d40d0e80587202c388161c00d0dc0586a03433016188ea09c05842024170160a81d04c0482201c0e816db80b6c409b5a04dab02ad380b6840aa4e02d2100e8f40f27a0493903c9a8124c4130b40a842 17 131071 7 127 11 2047 21 2097151
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d818c848c808c80894d88c283958380838081c7762f69735afa4cb9426940093430286f2648250524c1192f19001786164515830aeb0a030a0009c107c8001f 0x22160136d91e3540542c0220e238add1b56204e3501ada80d6cc03a3d01d1a8124e4092620a8620541d02a08815024048490242081b5a80dacc06c660462f02ad240b4b205a5105d22832524110ba098560442a8261501108b190440441e8220d40b05c058220240f01204813ac91634805d2404691019290119440442445d17c138b609c578aa29826d6c156a60ba5f04d2d82695c174a60ba4f05d2582e91c174860aa3f0551983257c132b609957064a983253c192960c947064a182a4fc152660b92f05c9582e49c172460885f0442d82215c110a60883f0441e8220d41105e0882b0441382208c1103e0481e0440d82205c1102604812992b7cc15b813ad606d6a04eb381b59a5cac7225628fa33023178136d71d3638d1a48469bc134d609a6705d3184697c074ba0ba5b02d2c84695c074aa0ba5302d288469142347e0ba3308cb78265ac132ce0c96308caf81e574192b60495908cab81e554192a604951064a48364fc192660b92f0649584649c17247180628a0242e80881b0240ed6f076b387b1ac3d8c60dc5b07db782edac1f6ce0bb6305dad83ad5c1f69e0bb4303d3781e9b80f4d606a6a03d3381a9980f4c60ca6203d2d8329680f4ae07a5603d1f8168f80f47603a3a03d1b80e8d80f46605a3203cb78125ac192d40796703cb301258c092b60795703ca781e538092860c94203c9f8124ec192740793703c9b0124cc0f25e0792e03c9683216819064078220240958d5bebaacf5c46bad231d5d16c236de0bb6b08db382ed8c176b611b5708da782ed0c234de0ca6b08d3383298c194b611a5708d2783290c1747e0ca3b08d1b82e8ceaa2c55315a5c89902848aa20df4606e0443581a1aa8a0ce0686604431cfc188110b73c05a9a02bc4c1581707e0583e0441d80e0e81706e03836044198160c81905e0482e044158540a81904f12026044118120880daec06d6604e34c19186108b203b6d01db480ed94076c203b4e819a103e9b4094d209a650253086e8f40746a0393204c3f00e1e80d0ec0387204c3700e1b4310d80386a01c3480e1a0130cc0386504c3200e188070c2038607582700e1080905c0382a0741300e0880703b0235001da6016d0011290ea05c0c42600e1203108803840036bf01b5b80d8f30f47101dbf00edf4076f803b7901dba81adc8076e205b7001da7400d080d4fc0fa7d07d3e0129e40d4ea06a72025388329c03747a03a3501c9901a1f8070fa1887c01c3d00e1e4070f00687601c3a81a1d0070e40387101c3801a1b8070d40686601c313a4138070840482e01c1503a098070440381d036bf01b5c813ad409d6603635027198158bc06c5d01daf02ad480769a03b4901da280ed040d49a04a4907d228129043547a03a3504cb500e4c80d0fc0387a0343b00e1c8070d4098660542f00e1480d09c0384d0342600e12807092038480342300e114310880384201c2080e1000905c0382a0f41300e0880703a03b6c02db00225a0310d8038680c43200e181de0a80ab7c7b9ae00ed30150900583801da601b5e80daed0646a8623301b1780d8ba03b5e055a900ed340769203b4501da083e934094920fa450252086a8f40746a0a96a054a502252007264f807e01c3d01a1d8070e40386a7703302a178070a50b04e01c26862130070940384901c244281180708a1884401c2100e104070800482e01c1507a098070440381d02db400ed901b0d8038680c43200e180112901884c01c24062110070800ab640bdae00ed3210cfc09d7a04ebb41d1f80d8f406c768323900ed78156a403b4d01da480ed14076820fa4d0252483e914094821aa3d01d1a80e4c9e40fc0387a0343b00e1c8150bc038528282700e134310980384a01c2480e1201b08c0384506c2200e10807082038400241700e0a81d04c0382201c0e86e8d0310d80386003d364091c2026f805b7007d3e0329c0374681887c01c3806f17c378ae0ab5b055a982ad2c0f4be0fa5b03d2b83e94c1d49607a4701d1f80e8cc152940a92201c2f80e16c070ae0385301c2580e1280708e1884601c1980e0bc1f05c0382b01c1380e08c070440381d 16 65535 6 63 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf547854abdaa81aa0280aa00268699064c6708dbc16a15a805c396c14f313c0491924048052004410fc53f00ec43614cc319686401804018 0x11adc08d6d04db482ad84136b20ab5105d36826994074ba05a5901d2a8169440f2ba0495903caa8125441104409b5b055a982e97c134b609a5705d2982a8fc154660795f03cad81e55c0f2a60793f03c9981e4bc0f2560792703c918220880f02409c6b0563182edbc136d609b6705db182ad3c156860ca6f04d3582699c194c60aa4f0552182e8fc174760ba3705d19822588112640892204437cf81b8110d60686a0443381a198110c6088620442a82213c1509c0884d0441f8160f8110760383a0441b80e0d81106605832044178120b81105a0482c0441581e0a81104e0782604412cf409011046048220440e82619011ac93a45802dac00ed50094b011a54044ac4d81f0130e806858046b84e11c0194e0089700343c0221c00748806d789b2b801b592668c808870044244ed9f80dcf406e769cb394dd5d811adc0ac5901db6816da4076ca05b6105daa8329b4094d20ca6502530832964112e4089580449902248a6a0fc0887a04c3b0221c8110b20885805c1f0220e81706c08832064170220a81904c08822024b00275e25aae006d6499a3245c12013add2d56d036334c515a3869203a5d02d2c80e9540b4a20795d024ac81e554092a2be0228b0244b59f013ce921574036360231525e6900ba4808d220325202328915058044244acd201749011a44064a4046510110912b45405e2a00e9124c2901694408daa016d30292700f93408c1c0331524c49014a4403ca2046d50096981693807c9a0460e0118a811a4408ca201b598138dd2d46d9622a823152366b32a34a949a480e9365049405a4902d2449c9180748a03a4402d2081e5364a29404949024a44905180f28a07944024a0c8c1297a044088380363701b1a40d8c408c610463001b1780d8b206c5290a2881adb80d6d206b62901b080e9b4074ca0696e024b481a588092c20c9600343101a149760440d812 14 16383 6 63 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xae85510ca614f2d868d534660a310508217fc8b6f21ab18b5415903276a539049b034d40a680522248d8746412261911047f13321b13ca88f1e3d151e800b48040340040 0x36b480e9b40b4d203a6502d3081e5b4092d207965024b0b0c0880dafc06d6e0363f01b1e40d8e562471b023800edf40b6f203b7502db881a9f8234fa11a7c0253c81a9d40d4e404a710653801a5c8112e006962608990364880d0fd5f07daf03e01a1e80d0f2068780343b01a1d40d0e806872044388221c00d0dc0686a0343301a18a6e0ab1f05402c1f00e0e80706c058320241703a0a81d04c04822036b90275a80d8d409c660362e80ed340b69203b4502da081a9340949211a450252081a5c8132d40694a044a402a4c8152440687e0543ed2c1f00d0ec068750343a01a1c8130d40986603425022124110900583e01c1d00e0d80b0640482e0541507a09809044089680e43601a1a0130c8088608f02a01b5eab08d55b4660362e80ed340b69203b4502da08469340949211a450252082a5c8152d40a94a044a402a4c8152454a07e0543ed241f00d0f4068760543a81a1d0150d51d0660342501a1240d0900583e01c1d00e0d80b0640482e0541507a098090451c06c04c32022520110915967e04ebd0371f80d8f406c76ac23900ed340b69203b4502da0836934094920da450252082a5c815294089480549902a48a900fc0687a0343b02a1c8150cb1a06402c1f00e0e80706c058320241702a0a81b04c0482204e370231780b4b205a51024ac8125440d0d4068660442e81a168130ac0885504c2a022116320880582e02c110275bc0dace06c6b0563182b16c176de06b6b035b382ed8c176b60bb57055a782ad0c194de06a6b0353383298c194b60ca570552782a90c1747e0ba3b05d1b82e8cc112b60895a044abd585581129e0894d044a282250c1127e0593e0449d8224dc1126605932044978124b8112560892704491812488110de0886d0343581a1a80d0ce068660443282218c110b60885a0442bc601581107e0583e0441d8220dc1106605832044178220ac1104e088230340d81a0681102e06816044098235b811ada05a5902d28812564092a20686a03433072158110aa0582e02c110271ac158c60bb6f04db5826d9c176c60ab4f055a18329bc134d609a670653182a93c154860ba3f05d1d82e8dc174660896faa0b70225ac112ce08963044b102253c1129a089450449f8164f81127608937044998164c81125e0492e0449582249c112460492204437d1c1b8110d60686a0443381a198110c6088620442ac501501107e0583e0441d80e0e81106e03836044198160c81105e0482e044158220a81104e0c82604411812088398e011a7c025380225c00d0e9330540473f0239f676adb525650563c82b1c4176fa0bb7501db6816da4076ca05b61065368129a4194ca04a61044b90225c0112b4089320449101a1e8110f2088780343b0221c8110e2088700343301a1940d0c80885a9a82b02e0f8110740b836044190320b8110540c826044114d95f2628c93145c08cbe0325c009ad80796c046b4cc51b8138bc09b690e5b080e9b40b4d203a6502d30d385b80f2da0796c024b481e5969a2c404961024b0300088156cc06b65035a680e8f40746a0985a0541101b1e01107006b4d01d1e80e8d4150b40a83a054114715b0136c808d6e046b6826da4156c20ba6d04d3280e9740b4b203a5502d2881e574092b207955024a8822174110b20885502c1701608811ade08d6e046b68271bc0d8cf5045f9822ed3d15e988aa06b6ba59b4d28d8e926c34834b08d378469b40d4d606a6708d3282e98c234be03a5d05d2d816964234ae03a5505d298169441749611a4708d1f82e8cc232de0696b034b383258c232be0795d064ad812564232ae07955064a9812544192961194708c9f8324cc1725e0c92b08c9382e48e8e094bf0220373f01b9f413afa06d750363482b184076fa05b7901dba816dc4176da06b650653e8129e40d4ea04a71034b901a588112c00895a044990224880d0fc0887da203e01a1b80d0d4068690343401a188110c2088600442d0261581707c0883a05c1b0220c81905c0882a06413022088138ba09c55035b482e9b40d4ca03a5d02d2c80e9540b4a20795d024ac81e554092a20884a044110275b8138dc06c660462f02ad641569203a5d02d2c80e9540b4a20ba4905d2281e574092b207955024a88325241928a0885a0442402208a848be06c579622981ad6c156960ab4305d2f81a96c0d4ae0ba5305d2782e92c1748e0ba430551f82a8cc192be0695b034ab83254c1929e0c94b064a383250c1527e0a93305c9782e4ac1724e0b92304425022088138be06c57035ad82ad2c174be06a5b0352b82e94c174960ba470551f82a8cc0f2be0695b034ab81e54c0f2960794703c9f81e4cc0f25e0792b03c9381e48c110940882204eb781b59c0d8d60ac5b05db781adac0d6ce0bb6305dad82ed5c1569e0ab430653781a9ac0d4ce0ca630652d83295c1549e0aa4305d1f82e8ec1746e0ba33044ad0224c8110df4406e04436822174110b60885a0442bd0c158110ab410540442782a1381109a0883f02c1f0220f40b0780883b01c1d0220dc0706c0883501c1a0220cc0b0640882f024170220b4090580882b03c1502209c0f04c08825a001202208c090440881d 17 131071 7 127 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d988a8c8a418a4088c67c3371e964b55e9859555940584456094f9a476146c24681440a410c37673740348b330629e5202714ed0e5a03ea03030300004b0001 0x1b6dd8336201d1e80e8d7042dc0696a034b35fc5880727c0393d01c9500e4981d0dc0d86203c1e81e0d40705c0382901c110120840b03a0e81602c0a8160500d4d403a6601d1f0368c80725c0392d03c370121b40705c0482d01c0f00e0480b0b00392e01c96df01b80705d7b02c01c0f036dbc136d609b67c39b180e9bc074dc03a6b0353500e99c074cc03a63c293100e8fc0747c03a3b01d1b80e8cefc4640396f01cb580e59c072c60393f01c9d80e4dc072660392f01c9700e4b40f0de0e86e0243581e19c090c77d06203c1f8120eef4074078370741b0120cc0705e0382e02c1680e07c0703c0381b01c0c80e04c070240481106e2f82716c138ae0dc5306d2f82696c134ae0da5306d2783692c1b48e0da4301caf81656c072ae0595302ca580e4bc1b25c0592b01c9381648c0b2440485f0242d81215c090a60384b024178360b80905604827024118120880903e0481d01c0d80e0680702e038160240a836dbc136d609b6706db180e9bc0b4d603a6702d3180e8fc1b47c05a3b01d1b8168cc0b4640496f024b581259c092c60493f06c9f0124ec0926e04933024990124bc0925a0392b01c9500e49c0724c049250243786e1b8090d60486a0243381a198090c60486202422de01100907e0d83e0241d8120dc0906604832024178160b80905a0381f01c0f00e077ea4be09a5b04d2bf1494f862be0995b04cabf0454f7825fba12bd9893e8848f400be0985b04c2be7c14f3a05f9b02bcb013e4c08f1803f8a01bbc80bddc04c0daec06d6601db6816da4076ca05b6106d368129a4134ca04a6104c3f01a1d8130dd6906c04c33026192d00a80583e01c1b0120b81b04c06d6e034335d01180b07c06c5e01d368169a4074ca05a6103cb68125a40f2ca04961036bf01b5b80d8e57347001dbe816de4076ea05b710353f0369f4234f804a790353a81a9c8094e20ca700343f5c81f00d0ec068740343701a1980b07c0383602417036098176de09b6b04db382ed8c194de09a6b04d3383298c1747e0ba3b05d1b82e8ced82dc06966b38aa0164f80726c0492e064930221bc110d608867044318221341107e0883b0441b8220cc1105e0882b0441382208c110320dd7cb52325a9172d48dc09c5e01d368169a4074ca05a6103cb68125a40f2ca0496101d2e816964074aa05a5103cae8125640f2aa049510442e822164110aa0885104e3781b19ede8bf6945db722bdb5154234de06a6b0353382e98c234be03a5d05d2d816964234ae03a5505d298169441749611a4708cb781a5ac0d2ce0c96308caf81e574192b60495908cab81e554192a604951064a583651c1725e0c92b08c9382e48ed809409d6e06eb6da9158074ba05a5901d2a8169440f2ba0495903caa8125440d8d409c69036330371840d8ac0d84a06e2f82716c138ae0dc5305d2f82696c134ae0ba5305d2782e92c1748e0ba43064af82656c132ae0c953064a783252c1928e0c94305c9782e4ac1724e0b9230442f82216c110ae088530441e8220bc11056088270441182207c1103608817044098375bed2adc09d6b036b502759c0dacc0dd6306eb15a11b8234de09a6b04d3382e98c1b4be03a5d05d2d8169641b4ae03a5505d298169441b2de0996b04cb383258c1b2be0795d064ad8125641b2ae07955064a98125441725e0c92b06c9382e48c1b0b56704806eb783759c1f6de0bb6b07db382ed8c176b60db5703d3781e9b80f4d606a6a03d3381a9980f4c60ca6203d2d8329680f4ae07a5603d1f8168f80f47603a3a03d1b80e8d80f46605a3203cb781e5b8092d607967024b1832588092b60c95a03cab81e5580f27e0793e0249d81e4dc092660b9320642d5d55bee2ace11b6f05db5846d9c176c60bb5b08dab8469bc194d611a670653183296c1b4ae0ba3f0651d8468dc174677015ab583701a19acc0ac0583e01c1b0120baca04c06d76036b30271a6b08c35945901db6816da4076ca05b6108d368129a4134ca04a6104cb9026588112c0c513206c910261f80d0f40687604c390261ba760db3006c04c350221a4110d00986604c32826190130c408861044300160f8070740383602c190120b81d0540e82602411022522400c806848036b701a58ac2294c413206c9101a1a80d0cd38055034250160f80b06406874 16 65535 6 63 11 2047 21 2097151
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5b59fb32665fd4b9995c5ea06504f952f1e3220739aa7300df1dbe032d45da0b02cff8962710ee2004400058a0b0006400c00102020004000800004 0xdc5f04e2d82715c1b8a609a5b06d2981292c1f2be0995b04cab85a54c1b29e0d94b06ca383650c1b25e0d92303c2f81216c0f0ae048530241181e07c090360781702409826dac1b6c60da6f06d3701e9ac0d4d409a670353301e98c1d4c40da45cf1220128fc0947c04a3d07cb78265ac132ce1696306c9f8364cc0f25e0392d06c958164a41b24e0392503c918164840f0de0e86e0243581e19c090c60d8620241c8120cc090620781f0740f01206c0f02e0481306c0900e5740b2b20395502ca88121a4090c20485d0242c812154090a20481abe00b0529bc134d609a67085318125bc092d604967024b18124f40925e0492b0249501249ef424c04923ce03701a1980b05c038260240f00e4b40b2520392502c9081e1b40f0ca0782d0241481e094090420d81a0740b04a97c134b609a570952983e57c132b609957084a983e4bc212560f9270849181e17c090b6078570242981e0bc0f03e0481b06c0d01e05c1d02c0481301caf80e56c072ae0395303c2f81216c0f0ae0485301c0f80e06c0702e0381302caf81656c0b2ae0595302c9a81e17c090b6078570242981607c090360581a02c0b8160580902606b6acd1b1664d401f2de0996b04cb384258c0727b9813c02c98e5c4c00f0de0486b03c3381218c1b07a0482103c0f81206c1b034078170740b01204c09adc04d6d02cac816544090d4068660742b0121540f05c0482d01c0d00e05809adc04d6d04d34836984134b207a5101cae816564072aa0595102434812184090ba0485504db5836d8c294de09a6b04d3388298c1b47e0da33024b7e545b8092d604967024b18125880927e0493d0249a8124bf1a25c0492b0249381248c092440486fca0370121ac090d4048670343301218c090c40483f06c1f0120f40905e0582e0241580e0a80904e038260241181208b246a805a3801d1a0524f00b2701493402c980175b80badb902590a5288165a40b2c20395d024ac80e554092a20786d03c3280e174090b2038550242883a0b8290440381a01c0b0429b80d4d406a660a5310168f80b47a0593902c988124a4092420783d03c1a80e0b40704a04819024088525b80b2c40492e0249681e0f80907a0382a01c130160580902b7b01406db7826dac136cf9136301d378169ac074ce05a6301d1f8168ec0746e05a3302cb7e3c5b80b2d60596a02cb381a5980b2c60596202c9fe384f80b2760593702c998164c80925e0492e0249681e1bc090d6078670243181e0fc1d07c0483b03c1b8120cf1a0640382b01c150120a40704e03826024118120840702e0381601c0a85ad7c136b609b570b5a983697c134b609a5706d298368fc1b4760da3706d1980e57c072b60395701ca980e4fc0725e0392e01c9580e49c072460d9220242f85a178090b60485702429812148090660482f0241581209c090460381f0240e80e05c0702a0381306db7826dac136ce0db6301d3780e9ac074ce03a6301d1f80e8f80747603a3701d198368c8092de1b96e024b581259c092c6049620249f8124ec092740493706c9b0124cc0725e0392e0249680e49c0724a0392301c9100e1bc410dc0386b01c3500e19c0d0cc0386301c3100e177160b80383f06c1f00e0ec0706e0383301c1900e09c0704c0382501c0f8120780703b84230c49aa60c900074798823801d1a5fc8c00b270039340241c01e0d0074da03a6501cb700e5b70c27d7f13201c9700e4a80724c0392203c3681e1940b03a0481902c0a8120470868803934c08ae6005100724805814 15 32767 6 63 11 2047 21 2097151
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1dae2b0955e8ab4255e2abc05702a3ab3b325e646958a0d0831f66bec07d02ec39d803b007600e715c62325a5ca0b9016c1a9123a6066386798033 0x7adc03d6d04d348429840b4b205a5101cb680e594072b20395103c2e8121640f0aa0485101d3501a9980b47c03a3d01cb700e5b40724c059250240c812044136d7bf36301d37ef89b8074d603a6a01d3381a998074c603a6201d1f8168f80747a0396f01cb700e5ac072ce03963de8b100e4e4072660393107c378261ac130ce0d86306c1f8360cc0705e0382d01c158120a40704e0e82501c1180e0840703e0381b01c0c80e05c070260d81102cb4816584072ba0595901caa8165440f0ba0485903c2a812144074de05a6b01d3381698c0747bbb16e034b30164b81b0de0986b04c3383618c0b05e0382b01c1381608c090320d81501cb680e5940725a0392901c9280e4840f05a0482903c128120840b25003924dc12f82696c134afb725301caf80e56c072ae0395301c9783617c130b60985706c298360bc1b0560d82706c1180e07c070360381701c0983697c0f4b609a5703d2980e17c070b60385701c2980e0bc070560382701c1180e57c072b60395701ca981217c090b6048570242980e07c070360381701c0981adab726c5b635001cb780e5ac072ce0396301c9e80e4841b0de0986b04c3383618c1b07bb503c02418ed00c00703e0381b01c0b80e04f5e2d8069640bcae0265501b031a5014d91aa0168e007469ae17c034ba6a0550072780593801c9a0164c01b031a401402eb700f5b40b2d40696601cab0165540b26a0392e01c96812164070a20581a02c0b6bc9100badc05d6d04d34eb8984074b203a5102cb4816584072ba0395503c2e8121640f0aa04851d59a66a88e00b2700d8380b41a026970134a80592801c926b117c138b609c57d4a2982696f504a603a4b01caf81656c072ae0595301c9785a17c130b60985706c2985a13c1b0961684706c218360bc1b0460581f01c0d80e05c0b02609a5b06d2980e57c0b2b60395702ca980e4bc090be0485b0242b81214c0905e038230240f80e06c0702fa524402c9400e490134b7a425301caf81656c072ae0595301c9781e17c130b6078570742980e0bc1d0460381b06c0c80e05c0b0260581104db5ec4d8c074dfb026e02d3580e99c0b4c605a6201d1f80e8f40746a0596fd68b70165ac0b2d405967034b301658c0b2c405945d38a200e4fc0727c0393d0b4378261ac130ce0d86306c1f8360cc0b05e0382b06c1480e09c0b0460582102c0f8160740b0360581a0240ce980600b02e058160740ae8c0500b0260481104db7026d88094dc04a6203d1f01e8f40725a0592901c928164840f07a078350341681a09409ade04d6e026b68269bc0d4d606a6704d3181e97c1d4b7a125906d2b81e94c1d4a20996f034b581a59c132c60795f01cae83a56c0b2b20e95701caa81e54c0b2a20f92f06c9583649c2d2460486b034350121a40d0ce06866024318121840d0ae068560342a81e0bc1d05c0482b03c1381208f2a0440781f0240d86e0680f02e0e81602409826dbc0d6d606b6704db18269bc0d4d606a6704d318368fc1b4760da3706d198125bc092da0496b024b501259c0d2cc049650249f8364f80927604937024998124c80925e0492b0249501249efa24c04923024378261b8090da0483f06c1f0120ec0906e04833024190120bc0b05c0482b01c1501209c0704c048230241101207c0903c0481d 15 32767 6 63 11 2047 21 2097151
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe30f8c0e207745d71b542d503444d103401d0033c1cd0b340cc07300c90efcabd0aec2bb02e81b31ecc0af121e879392313a382710900009 0x3ba6a80393cec898774903bc6c1dc25402d1e00e4b3ae241af16c0bcae758533a22780d818e780a7505101f029d9250e98a27604b01f029d6254ea0980164a3a6249d1244e79220164a01f249da35402d1c75c8d35c2f9d516ce90aa740530072780d818e700a036973944780d82803c12728913986a80da7ce592a724930094780d83803c1a71c950094780782c06c1001adac0d6d406b66fa122fa49100d47e06a3e0351e8265bc0d2d60696704cb1efc4ff62267e312f01c96f7c4ac0b253db12701c92f3448c0b2420986f0343581a19c130c60d83f06c19f200bc1d05a0d82b02414f1809c1d04a0d82302410e4407c1b0378701706c09826db8136c405a6e02d3100e8f80747a0393d01c9a80e4b40724a0782d0241481e0940904203d6f02eb700f5b4134de06a6b0353382698c074be03a5be212c80e95c074a603a5101cb581a5a8072d20396701cb300e58c072c20395701cab00e5540725e0392e01c9580e49c07247b012204c3781a1ac0d0ce0986301c2f80e174070b60485901c2b83a154070a60385107c178520ac1f04e1482301c0f80e06c0702e0381304db7026d88074dc03a6202d1f0168f40b2720593102c948164840f05a0482903c12812084136de06b6b035b3826d8c074de03a6d02d358169a8074ce06a6601d3280e8ff7a47c05a3b01d1b8168cc0b4640396f01cb700e5b40b27fc213e02c9d8164dc0b2660593202c978164b80b25a0986f0343581a19c130c61683f0841d8420dc410660582f01c1580e09c0b0460581f02c0e81606c09032058170740a81604c0902210b7c035ba7009500747805a3802d1a00e8c00b25003924 14 16383 6 63 11 2047 21 2097151
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e2a41aadde5ec5d35ad02393ccd9e3f4f159408848371a1b800dc006e00370019050c80064002f0617800b808247012000802038101c000d020307018000c0004040004 0x2b1bc09c6b02719c0ac6300edbc05b6b00ed9c05b6300ed3c0ab4e016d2c03b47016d0c05b420329bc09a6b02699c0ca6302a93c0aa4b02a91c0aa430168fc05a3d00e8ec03a370328d405a330225be0116e0225ac0896702258c0896202253c0a94e02252c0894702250c089420164fc0593d00e4ec0393a00e4dc039360224d6001340224bc0892b0224a808927032498089230161bdff06e0161ac0586a01619c0686601618c058620161548105401613c0a84e01612c0584701610c058420160fc0583e0160f40582f0120b80582b0160a805827032098058230120880381f00e0780381d02ad7c09b5b026d5c0db5301697c05a5b01695c05a530168fc05a3b0168dc05a3301257c0495b01255c049530124fc0493b0124dc049330124bc0492b01249c0492302e17c0885b02615c0885302a0fc0d83e0220ec0a8370220cc0b8320160bc0582b01609c0582301206c0481a01205c0481601204c0ab5f026d6c09b57036d4c03a5f00e96c03a5700e94c03a3f00e8ec03a3700e8cc0495f0465780495b01255c049530125480493f0124ec0493a0124dc0a9360124cc0392f00e4b80392b00e49c0392300e4880c85f02216c0985702214c0a83f0220ec0a8370220cc0382f00e0ac0382700e08c0481b0220640481701204c0481102b1bc09c6b02719c0dc63046dbc09b6b026d9c0bb63036d3c0ab4b02ad1c0bb430129bc11a6e0129ac04a6701298c04a6201293c04a4b01292804a4702a91804a430128fc0ba3e0128ec04a370128cc04a320125bc1196e0125ac0496a01259c0696601258c0496201253c0d94e01252c0494701250c049420124fc0593e0124f5fd13c0124ec0393a0124dc039360124d5fc1340124cc049320124bc0492e0124b40c86f0221ac0986702218c0a84f0361380884b02a11c088430321080b83f0220ec0b8370220cc0482b0120a80882901209c0482601208c0482101205c0481603205407d6e01f5b409b6902ad840ab5902ad440ba6d02699403a5d01696403a550169440796d01e5940795d012564079550125440a93e02a4c80b92a02e498088690221840885d022164068550121440b82e0220880881d0220540ac6f0271ac09c6702b18c0bb6f026dac09b6702ed8c0ab4f02ad2c0ab4702ad0c07a6f0129ac07a6701298c07a4f02a93804a4b01e91c04a4302a90807a3f0128ec0ba3a01e8dc0ba360128cc0896f0225ac0896702258c0894f02252c0894702250c0893f02e4f80893b0224dc089330224c80492f0124b80892d01e49c0892501248c049220221bdfa06e01e1ac0686a02219c0686601e18c088620221542405402213c0a84e01e12c0884701e10c088420220fc0583e01e0ec0383a0220dc0383601e0cc0583201e09c0c8260220940481f0120780481d02b1bc09c6b02719c1ec6303edbc09b6b026d9c0bb6303ed3c0ab4b02ad1c0bb4301e9bc0ea6e0269ac06a6a01e99c06a6603298c0ca6201e93c0ea4e02a92c07a4703290c0ca4201e8fc05a3e0328ec03a3a01e8dc03a3602e8cc05a3201e5bc0e96e0125ac0796701258c0c96201e53c0494b02a5280794702a5180494301e4fc0b93e0124ec079370124cc0b93201e4bc0892e0224b40c86f0221ac0986702218c0a84f02212c0a84702210c0b83f0460f80883b02e0dc088330320c80482f0120b80482d01207c0481e01e06c0881901204c048120220440ac6f0271ac09c6702b18c0bb6f026dac09b6702ed8c0ab4f02ad2c0ab4702ad0c04a6f0129ac04a6701298c04a4f02a93804a4b01291c04a4301290804a3f0128ec04a3a0128dc0ba360128cc0896f0225ac0896702258c0894f02a5380894b02251c089430225080893f0224ec089370224cc0492f0124b40492b0124a804927012498089250121bc1d86e0121ac0486a01219c0686601218c048620121540405401213c0a84e01212c0484701210c048420120fc0583e0120ec0383a0120dc038360120cc048320120bc0482e0120b40481f0220780481d958d7c09b5b026d5e4b35392497c09a5b02695e4825391c8fe4523b8fc8de3a2338e057c0995b02655e371538d84fe3413b8b84de2b1338a84be2712b87449e1c12386817c0985b02615e1805385c0fe1503b83c0de0a03381c0be0302b80809dfe0237ec07df901b7e005df70130275b806a6a0265bc0696b01a59c09963016564039550261bc0686b01a19c098630121640d85503607c0d81b03605c0d81301ada806b6601a8f806a3d01a8f1e712d7884a5dc125768485cc02d0360a5c702503608406d687c4d4006a507c01700d8507b85300d8187b405006d6801a96c06a5a01a95806a4b02657c0695b01a55c099537cc53df214b7bc51dec1437004bdb212302617c0685b01a15c098537ac13c0d84b7a811c0d8430360bc0d82364807c0d81b62405c0d8137a0971e523c7844a003924794911e73540429f1e625479093005a3c7804e003934784911d8124788d51e023c0168c003934 17 131071 7 127 11 2047 22 4194303
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa808a78cf9493647958892e073678335bfc26da49a62167c39931861c617b185bc615d245524549174e879292241520efab36ca4b2d129668902b1eea453510bd202416038b0001c 0x371ba2246200ed3403b458849b806a6a01a99a1f26200e93803a4d00e8e803a3603a5b80d96201e5340794500e4f80393900e4c8049310164b40e9260164940592402e1240b84100e0e40a8310460b4088290460940882102a0640a8110371bc09c6b02719e2546300edbc03b6e00edac06b6a00ed9c03b6600ed8e2336200ed3c03b4e00ed2c03b4700ed0e1e34200e9bc03a6b00e99c03a6300e93c03a4b00e91c03a4300e8fc03a3e00e8f40796f03a5b80496b01e59c0496307e5880794f01252c1a94a01e51c0e94601250c0393f00e4f80593d00e4bc0392e00e4ac0392900e48c039220124841186f0261ac0986702e18c1184f02e12c0d84702e10c0383f0460f40383b00e0e40383700e0d4038330220c40382f00e0ac0382900e09c038230320840481f01e06c0b81901e05c0481302e0440dc6f0271ac09c6703718c03b6f016dac03b67016d8c03b4f036d3805b4b00ed1c05b43016d0804a6f0129ac04a6701298c04a4f03693804a4b01291c04a4301290804a3f0128f403a3b00e8e803a3700e8d804a350125bc1196e0125ac0496a01259c0696601258c0496201253c0d94e01252c0494701250c049420124fc0593e0124f40392f00e4b80392d02e1bc0986b02619c0b86302e13c0b84b02e11c0b8430160fc0383b00e0dc058330120bc0482d0120ac0482702e0940482301207c0481d01206c0881901205c0b81501204c048110271b809c62022db808b6202ad381cb4d00e8f405a3900e8d405a3101e4f40493901e4d40493102a1340a84501a0f4098350220c41a82e02a08808d6f0235b808d6d026dbc06b6b01ad9c09b6302ad7c1cb5b86cd640ab57072d4c1cb510269bc06a6b01a99c09a6304697c03a5d02e96c05a5904695c03a5502e94c05a510468fc0aa3b02a8dc0ba330265bc0696b01a59c0996304657c0e95d03256c0495904655c0e95503254c049510464fc0a93b02a4dc0c93302e4bc0c92b04649c0b92301a1ac0686a0221a40686701a198088630221840685701a1580685502a0fc1c83e0220ec0a8370220ce0e03202e0bc1c82e0220ac0b82702208e0102203207c0881b03205c08813026d7c06b5b01ad5c09b5302ad3c0ab4b02ad1c0ab4302697c06a5b01a95c09a5302e93c0ba4b02e91c0ba4302a8fc0aa3b02a8dc0aa3302657c0695b01a55c0995303253c0c94b03251c0c94302a4fc0a93b02a4dc0a93302e4bc0b92b02e49c0b92302217c0885d01a16c068570221540684b0220fc0883b0220dc088330220bc0882b02209c0882302207c0881b02205c088130271bc06c6b01b19c09c63026dbc06b6b01ad9c09b6302ad3c0ab4b02ad1c0ab430269bc06a6b01a99c09a6302a93c0aa4b02a91c0aa4302e8fc0ba3b02e8dc0ba330225bc0896d01a5ac0696a01a59c069660225940894f02a5380894b02251c089430225080893f02e4f80893b0224dc089330224c80892f0224ac0892702248c0886f0261b80886d0221561905402213c0a84e02212c0884702210c088420220fc0583e0220ec0383a0220dc038360220cc058320220bc0482e0220ac0882a02209c0c82602208c0482201a07c0681e01a07409c6b02b18c0ab6f02adb809b6b01ada809b6701ad980ab63072d8808b4f022d3808b4d0469bc09a6b02699c0ba6302a93c0aa4302a8fc03a3d02a8ec05a3902a8dc03a3502a8cc05a310465bc0996b02659c0c96302a53c0a94302a4fc0e93d02a4ec0493902a4dc0a93502a4cc0493102e4bc0c92b04649c0b92302a1bc1c86e0221ac0986702218c0a862022124088430221040a82f06a0b80882b02a09c0882302a0880a81f0360780881b02a05c0881302a04809a6902e98403a5d01696403a55016944099690325840795d01256407955012544088690221840885d022164068550221440bb6f026dac09b6702ed8c0ca6f0269ac09a6703298c0ba3f02e8ec0ba3702e8cc0896f0225ac0896702258c0894d0224fc0893b0224dc089330224bc0892b02249c089238581b80686659c1500583e00e0d80482e0320980881e00e8f405a3900e8d405a3101e4f40493901e4d40493102a1b40986502a0f4068390260d40883100e97c03a5b00e95c03a5303657c0995b02655c0c95300e4bc0392b00e49c0392302a17c0885b02615c0885300e0bc0382b00e09c0382302a07c0881b02a05c0881301697c05a5b01695c05a5303657c0995b02655c0c9530164bc0592b01649c0592302a17c0885b02615c088530160bc0582b01609c0582302a07c0881b02a05c0881303697c07a5b02695c07a5303e57c0995b02655c0b95301e4bc0b92b03649c0792302a17c0885b02615c0885301e0bc0882b02a09c0782302a07c0881b02a05c0881304697c09a5b02695c0ba5301257c0495b01255c049530124bc0492b01249c0492302a17c0885b02615c0885302a0bc0882b02a09c0882301207c0481b01205c0481301b1aa144620469bc09a6b02699c0ba6300e9361324c016906122400365bc0996b02659c0c9630365361114c0125061014002e4bc0c92b03649c0b92302a1bc0886b02619c0886302a1340883102a0bc0882b02a09c0882302a07c0881b02a05c088130235b808d6d01696405a510125640495101a1a806866072158088550221140a83e0220f40582e0160880881d02205408d6e0235b409b6902ad8409b5902ad440ba6d02699403a5d01696403a550169440795d01256407955012544088690221840885d0221640685502e0b808822026d6c0ab5302e97c09a5b02695c0ba5302a8fc0aa3301257c0495b01255c049530124fc049330124bc0492b01249c0492302217c0885b02215c088530220fc0882f0220ac0882702208c0481f01206c04817026d6c0ab5302e97c09a5b02695c0ba5302a8fc0aa3301e57c0995b01e55c0c95301e4fc0a93301e4bc0b92b01e49c0b92302217c0885b02215c088530220fc0882f02e0b80882b02209c088230220880881f0320780781702204c088120271ac0ac6302edbc09b6b026d9c0bb6302ad3c0ab430329bc09a6b02699c0ca6302a93c0aa4302e8fc0ba3b02e8dc0ba330225be0e16e0225ac0896702258c0896202253c0894d0225140893f02e4f80893b0224dc089330224c80892f0324b80892b02249c089230224880886f8341b80886b01a1a80886701a19808863022188088554501500884f02a1380884d0220fc0583e0220ec0383a0220dc038360220cc058320220bc0482e0220b60c02c0220ac0882a02209c0c8260220960b02402208c0482202ad7c09b5b026d5c0db5300e97c05a5b00e95c05a5300e8fc05a3b00e8dc05a3301257c0495b01255c049530124fc0493b0124dc049330124bc0392b00e49c0492302e17c0885b02615c0885302a0fc0d83e0220ec0a8370220cc0b83200e0ac0382701608c0381f01206c0481a01205c0481601204c0ab5f026d6c09b5706ad4c07a5f02696c07a5703a94c07a3f02a8ec07a3703a8cc0395f01656c0395701654c0393f0164ec039370164cc0392f0164ac0392701648c0b85f02216c0985702214c0a83f0220ec0a8370220cc0b82f01e0ac0382702208c0381b0220640381701604c0581102b1bc09c6b02719c1ac6300edbc05b6b00ed9c05b6300ed3c05b4b00ed1c05b430169bc11a6e0169ac05a6a01699c06a6601698c05a6201693c11a4e01692c05a4701690c05a420168fc05a3e0168f41196f0265ac0996703258c1194f02a52c0a94703250c0593f00e4ec039370164cc0592f0164b40592b0164a8049298244a0059270164980e925820490059230124840b86f0721b80886b02619c0886302e1880a84f06a1380884b02a11c0884302e1080383b00e0e80883900e0dc038360160cc0583100e09c0382600e0940b81f02206c0b81a02e05c1181602204c03d6e00f5b409b6902ad840ab5902ad4403a6d00e99403a5d00e96403a5500e94403a3e02a8c80795d01256407955012544088690221840885d022164068550161440382e00e0880ab5f026d6c09b5702ad4c03a5f00e96c03a5700e94c03a3f00e8f803a3b00e8dc03a3302a8c80495f01256c0495701254c0493f0124ec049370124cc0392f0124b40392b00e49c0392500e48c0885f02216c0885702214c0883f0220ec088370220cc0382f00e09c0382301207c0481b01205c0481302ad7c09b5b026d5c0ab5300e97c03a5b00e95c03a5300e8fc03a3b00e8dc03a3301e57c0995b01e55c0c95301e4fc0a93b01e4dc0a93300e4bc0392b00e49c0392302217c0885b02215c088530220fc0883b0220dc0883300e0bc0382e00e09c0382300e0880881f01606c0781702204c0ac6f0271ac09c6702b18c03b6f00edac03b6700ed8c03b4f00ed3803b4b00ed1c03b4302ad080ca6f0269ac09a6703298c0aa4f02a92c0aa4702a90c03a3f02e8f403a3b00e8dc03a3500e8cc0896f0225ac0896702258c0894f02252c0894702250c0393f00e4f80893d00e4dc0393500e4cc039320224bc0892b02249c0892300e1be0606e00e1ac0386a00e19c0686600e18c0386200e154ed05400e13c0a84e00e12c0384700e10c0384200e0dc0383600e0d40382f0120b80382d8140b00382b00e0a803827032098038258100900382300e0880381f0160780381d02b1bc09c6b02719c1ac6300edbc03b6e00edac06b6a00ed9c03b6600ed8c0bb6200ed3c03b4e00ed2c03b4700ed0c0bb4200e9bc03a6b00e99c03a6300e93c03a4b00e91c03a4300e8fc03a3e00e8f40f96f0265ac0996703258c0f94f02a52c0a94703250c0393f02e4f40393b00e4e40393700e4d4039330124c40392f00e4ac0392700e48c0b86f0221ac0986702218c0a84f02212c0a84702210c0383f00e0f80583d00e0bc0382e00e0ac0382900e08c038220220860002002e07c0881b02e05c088130235b808d6d02ad640ab5100e97403a5502a8f805a320325740c9550164b40c9250161a806866072158058550161148204402a0f8058320160b80582d02ad7c09b5b026d5c0ab5300e97c03a5b00e95c03a5300e8fc03a3e00e8ec03a3700e8cc0aa3203257c0995b02655c0c95302a4fc0a93b02a4dc0a93300e4bc0b92d00e4ac0392700e4940392301617c0585b01615c058530161140583f0160ec058370160cc0382f00e0b80582d01607c0581b01605c058130175b805d6d02adb409b6502ad640ab510169a405a6100e97405a5900e95405a5102a8f805a320265a40c96101e5740495901e554049510221a4088610221740885901a1540385102a0f808832 18 262143 7 127 11 2047 22 4194303
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9477a253b33dc8a2d2e36724aec9b4fcd97614964a274909947ecc3be71c730d51d60942e44160248f42346694ab0765e11d308c0034241a000314014080a0005000005 0x5d6e00f5b405a6a01a99803a5601695403a3e00e8f40495900e5440592a0164980885900e14405d6e0175b409b6906ad8403b5900ed4405a6901698403a5d00e9540795d012564079550125440b86d0261940b85d0221640b85502214409b5b036d4c03a5f01696c03a5701694c03a3f01257c0495b01255c049530124fc039330124bc0392b00e49c0b85f02616c0985702a14c0a83f02a0cc0582f00e0ac0382701608c0481f01206c0481701204c09b5b06ad4c03a5f01696c03a5701694c03a3f01e57c0995b01e55c0e95300e4fc0e93300e4ac0d92900e49c059230164840b85f02616c0985702a14c0a83f02a0cc0582f00e0ac0a82900e09c058230160840b81f01e06c0781702a04c09c6b06b18c03b6f8f8db805b6b00ed9c05b63016d8803b4f00ed3403b450169be3d26e0169ac05a6a01699c06a6601698c05a6200e93c03a4e00e9341196f0265ac0996703658c0d94f03650c0593f00e4ec0d93900e4dc059330164c40592f0164b40592b0164a8049298f04a0059270164980e9258ec490059230124840b86f0261ac0986702a18c0a84f02a10c0583f00e0ec0a83900e0dc058330160c40582f0160b40582b0220a40582702e094058230160840b81f02a06c0b81702a04c09c6e02718804b6e012d8807b4e01ed3403a3d0168e403a350168c40794d01e5140693d01a4d41183d0220e4118350220c404d6f0135b804d6d026dbc06b6b01ad9c09b6301ed7c0eb5b8e4d640db5701ed4c0eb510269bc06a6b01a99c09a6301e97c03a5d03a96c05a5903a95c03a5501e94c05a5103e8fc0da3b0368dc11a330125ac0696a0125a40696701a598049630125840695701a5580695501e4fc0e93e0124ec079370124ce2d13201e4bc0492b0464a80792703a498049230261bc0686b01a19c0986301e17c0e85d03216c0885903a15c1185501e14c088510460fc0c83b0360dc0c8330460bc0c82b03e09c0c82301207c1181d01e06c0781703a054048130271bc06c6b01b19c09c63026dbc06b6b01ad9c09b63036d3c0db4b036d1c0db430129bc04a6d0129ac04a6a01299c06a6601299404a4f03693804a4b01291c04a4301290804a3f0128ec04a3a0128dc1fa360128cc0496f0265b80496d01253c0d94e01252c0494701250c049420124fc0593e0124ec0393a0124dc039360124cc049320124bc0492e0124b40986f01a1ac0686702618c0c84f03212c0c84703210c0c83f0320ec0c8370320cc0482f0120b40482b01209c0c82501208c0481f0120740481b022064048170320540481301204409c6b03718c0db6f036db807b6b01ada809b6701ad9807b6303ad8804b4f012d3804b4d03e9bc09a6b02699c11a6303693c0da4301e8fc03a3d0368ec05a390368dc03a3501e8cc05a3101e5bc0e96e0125ac0796701258c0d962012524049430125040792f03a4b80492b01e49c049230364881186f0261ac0986702a18c0a84f02a10c0783f03a0f40a83b0220e40d8370360d4078330220c41182f02a0ac0f82702a08c0481f01e06c0a81901e05c0481302a04403a5d01696403a55016944049690125840495d012564049550125440492a06a4980a85d0221640a8550221440481d02a05411b6f026dac09b67042d8c04a6f0129ac04a6701298c04a4d0128fc04a3b0128e804a3706a8d804a338d45b8069660164f8039360124b80a86f0261ac0986702a18c0a83f02a0ec0a83702a0cc0482f0120b40482b01209c0a82501208c0881902a05403a3d0168e403a350168c40796d01e5940793d0124e4079350124c40d92a03a4980a86d0261940a83d0220e40a8350220c40a81d02a05403a5f00e96c03a5700e94c0795f01256c0795701254c0392f00e4ac0392700e48c0a85f02616c0985702a14c0382f00e0ac0382700e08c0481f01e06c0781701204c05a5f01696c05a5701694c0795f01256c0795701254c0592f0124ac0592a01649c0592601248c0a85f02616c0985702a14c0582f0160ac0582701608c0481f02a0740781b01e05c0a81501204c0ab5f026d6c09b5702ad4c0f95f02656c0995704254c0a93f02a4ec0a93702a4cc0785f01216c0785701214c0783f0120ec078370120cc0781f01206c0781701204c0ba5f02696c09a5702e94c0795f01256c0795701254c0792f0124ac0b92a01e49c0b92601248c0885f02216c0885702214c088450220bc0882b02209c0882301207c0881d01e06c078170220540481301b1aa3346203e9bc09a6b02699c10a6300e9363224c0169063124001e5bc0496b01e59c049630365340493101e4bc0492b0364a80792703a4980492302a1bc0986b02619c0a86302a1363004c0221062f04002a0bc0a82b02a09c0a82301207c0a81d01e06c0781702a054048130135b804d6d01696405a510125a80696603a5580495501e4f80493d00e4a803926022164088510120740c8150135b804d6d026da40db61026d6407b5100e97405a5900e95405a510125a4049610125740495503217408859032154088510271ac0dc63046dbc09b6b026d9c16b63036d3c0db430129be2d26e0129ac04a6701298c04a6201293c04a4d01291404a3f06a8f804a3b0128dc04a330128c80496f8b05b80496b0125a80496701a598049630125880494f0365380494d0124fc0593e0124ec0393a0124dc039360124cc049320321bc0986b02619c0a86302a13c0a8430320fc0a83b0320dc0a8330120bc0482b02a0a40482701208c0482101207c0481d01206c0881901205c0c81501204c048110371bc09c6b02719c1ac6300edbc05b6b00ed9c05b6300ed3c05b4b00ed1c05b430169bc1fa6e0169ac05a6a01699c06a6601698c05a6201693c1aa4e01692c05a4701690c05a420128fc04a3e0128f40796f0125ac0796701258c0794f03a5380494b01e51c0494306a5080393b00e4e80493900e4dc039360124cc0493100e49c0392600e4940b86f0261ac0986702e18c0b84f02e12c0b84702e10c0583f00e0ec0b83900e0dc058330160c40582f0160b40582b0220a40582702e094058230160840481f02e0740781b01e05c0b81501204c0ab5f026d6c09b5702ad4c03a5f00e96c03a5700e94c03a3f00e8f803a3b00e8dc03a3302a8c80495f01256c0495701254c0493f0124ec049370124cc0392f0124b40392700e4940392302217c0885b02215c088530221140883f0220ec088370220cc0382f00e0ac0382700e08c0481f01206c0481701204c0db5f026d6c09b57036d4c03a5f00e96c03a5700e94c03a3f00e8ec03a3700e8cc0495f0465780495b01255c049530125480493f0124ec0493a0124dc0d9360124cc0392f00e4b80392700e48c0392203217c0985b02615c0c8530320fc0c83b0320dc0c83300e0bc0382b00e09c0382301207c0481b02e0640481701204c048110371bc09c6b02719c0dc6300edbc03b6b00ed9c03b6300ed3c03b4e00ed2c03b4700ed0c0db420129bc11a6e0129ac04a6701298c04a6201293c04a4b01292804a4703691804a4300e8fc03a3e0128f403a3700e8d403a3300e8c80396f05a5b80396b00e5a80396701a5980396300e5880394f0365380394b00e51c0394300e5080393700e4d80393500e4bc0492e00e4b40c86f0261ac0986702e18c0c84f02e12c0c84702e10c0383f00e0ec0383700e0cc0482f0120ac0b82901209c048230120840381f00e0740381b00e068088198a40600381700e0580c8158a00500381300e0462235000ed322634800ed121f34001692003a440125200794400edb403b6500e9b803a6d89093a1f24200e8f803a3a00e8d803a3201e5b4079650164b404929016494049210460b4088290460940882100e9122025400e8d0059240220a01c824 17 131071 7 127 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe258e7f2b301f7e34b19b52cc25d730fbe7fd03fe01fa0afd007d42bea01f00af6837b403d015e506d4bc65c929d25059261c22d4712a8085203698154c07a6024320024 0x1b5e806d7601b17806c5d00ed3405b4900ed1405b4103a93404a4903a91404a4101a5e80997202a5480a94a0225200a9420225000a93a02a4c80a92a02a4880987e01a1e8068760261c80a85e02a14a6004e02a1341c84c02a128088490221225f04602a1141c84402a108088410221000583e00e0e8038360160c80482e02a0a81e82601208809c6f01b1ac06c6702718c09b6f01adac06b67026d8c0ab4f02ad2c0ab4702ad0c09a6f01a9ac06a6702698c0aa4f02a92c0aa4702a90c0ba3f02e8ec0ba3702e8cc0896f0225b40696b01a5a80696701a5980896502253c0a94e02252c0894702250c089420224fc0593e0224ec089370224cc059320224bc0892b02249c089230221561905402213c0a84e02212c0884702210c088420220fc0583e0220ec0383a0220dc038360220cc058320220bc0482e0220ac0882a02209c0c82602208c0482201a07c0681e01a07409c6e02718808b6e022d880ab4e072d3403a3d0168e403a350168c40793d0124e4079350124c40a8220235bc08d6e0235b409b6f01adac06b67026d8c0ab5f072d6e5c35902ad5c1cb53072d4409a6f01a9ac06a6702698c11a5f00e9740ba5b01696411a5700e9540ba5301694411a3f02a8ec0aa3702e8cc0996f01a5ac0696702658c1195f01e5740c95b0125641195701e5540c9530125441193f02a4ec0a9370324cc0b92f0324ac1192702e48c0686a5500c8c70220271bc06c6b01b19c09c63026dbc06b6b01ad9c09b6302ad3c0ab4b02ad1c0ab430269bc06a6b01a99c09a6302a93c0aa4b02a91c0aa4302e8fc0ba3b02e8dc0ba3301a5a8089420224c80886f0261b80886d0221540884f02a1380884b02211c088430221080883f0160f80883b00e0e80883700e0d8088330160c80882f0120b80882b01e0a80882701e098088230120880881d0271ac0ac6302adbc0ab6e026dac06b6a026d9c06b6602ad8c1cb62022d3c08b4e022d3411a6f0269ac09a6702e98c0aa4f02a90c0aa3f00e8f40aa3b0168e40aa3700e8d40aa330168c41196f0265ac0996703258c0a94f02a50c0a93f01e4f40a93b0124e40a93701e4d40a9330124c40b92f0324ac1192702e48c0a86202a0880a81202b1bc09c6b02719c1ec6303edbc09b6b026d9c0bb6303ed3c0ab4b02ad1c0bb4301e9bc07a6e01e9ac06a6a01e99c06a6601e98c0ca6201e93c07a4e01e92c07a4701e90c0ca4201e8fc05a3e01e8ec03a3a01e8dc03a3601e8cc05a3201e5bc0796e0125ac0796701258c0c96201e53c0494b02a5280794701e5180494301e4fc0793e0124ec079370124cc0b93201e4bc0792e01e4b40c8320120480ac6f0271ac09c6797918c11b6f026dac09b6702ed8c11b4f02ad2c0ab4702ed0c11a6f0269ac09a6703298c11a4f02a92c0aa4703290c0ba3f0328ec11a3702e8cc0996a9745897014a54c508fc13a3184c84e12a02c4881c86f96c1b80886b01a1a80986701a198088639681880a84f9641380884b02a11c088434f01080b83f0160f80883b00e0e80b83700e0d8088330160c80c82f0120b80882b0bc0a80c8279600980882301208809d6e01ada809a6f01a9ac06a6702698c05a5900e9540996f01a5ac0696702658c049590365540d92f0364ac0d92703648c0986f01a1ac0686702618c0885902a1540a82f02a0ac0a82702a08c0a81f02a06c0a81702a04c10b7c954d7005b4c06a92003a44016d3003a3c06a8c25304c02a1000db7c944d7004b4c03652007944012d300793c0364c00ab7c938d7008b4c02a1201c844022d301c83c02a0c006c6b01b1a806c6601ad3c06b4e01ad3409a6f01a9ac06a6702698c1aa4f06a90e5423f00e8f41aa3b0168e65223700e8d41aa330168c40996f01a5ac0696702658c0d94f03650e5013f03a4f40d93b0124e64f13703a4d40d9330124c41a92f0364ae2512703648c0986f01a1ac0686702618c0a84f02a10e4d03f0720f40a83b0220e64c0370720d40a8330220c41a82f02a0ac1a82702a08c0d81f02a06c1e81702a04c09c6e02718805b6e016d8803b4e00ed3403a4d00e91403a3d00e8d40793d0124e4079350124c41183d0220e4118350220c403d6f0175b803d6d026dbc06b6b01ad9c09b6300ed7c03b5b928d6403b5700ed4c03b5100e9ac06a6a00e9a403a6700e99803a6300e98403a5700e95803a5500e8fc03a3e00e8ec03a3700e8ce3e2320265bc0696b01a59c0996300e57c0395d00e56c0495900e55c0e95500e54c0395103e4fc1193b03e4dc1193300e4bc0392b00e49c039230261bc0686b01a19c0986300e17c0385d00e16c0885900e15c1185500e14c038510460fc0b83b0460dc0b83300e0bc0382b00e09c0382304607c0b81b03e05c0b8130271bc06c6b01b19c09c6300edbc03b6d016dac05b6a00ed9c06b6600ed9403b4f06ad3805b4b00ed1c05b43016d0803a6f00e9b803a6d01693c1aa4e01692c05a4701690c05a420168fc05a3e0168f40996f01a5ac0696702658c1194f04252c1094705a50c0593f00e4ec039370164cc0592f0164b40592b0124a40592703a494059230124840986f01a1ac0686702618c0b84f02e12c0b84702e10c0583f00e0ec038370160cc0582f0160b40582b0220a40582702e094058230160840b81f02e06c0b81702e04c09c6b06b18c03b6f06adb803b6b00eda803b6701ad9803b6300ed8803b4f016d3803b4d00e9bc03a6e00e9ac03a6700e98c1aa6200e92403a4300e9040f96f0265ac0996703658c0d94f03650c0393f00e4f40393b0124e40393703a4d40393300e4c40392f00e4ac0392900e49c039230364841186f0261ac0986702a18c0a84f02a10c0383f00e0f40383b0220e4038370460d40383300e0c40382f00e0ac0382900e09c0382302a0840d81f02a06c0f81702a04c05a6901698403a5d01696403a550169440795d012564079550125440a85d0221640a85502214403b6f016dac03b67016d8c03b4d9189b806a660168f80d96f0265ac0996703658c0593f00e4ec039370164cc049290364940a86f0261ac0986702a18c0583f00e0ec038370160cc0882902a0940a81f02a06c0a81702a04c03a6d00e99403a3d00e8e403a3500e8c40793d0124e4079350124c40a86d0261940a83d0220e40a8350220c40db5f01ed6c09b5701ed4c0395f00e56c0395700e54c0393f00e4ec0393700e4cc0a85f02616c0985702a14c0783f02a0ec0a83701e0cc0381f00e06c0381700e04c03a5f00e96c03a5700e94c0495f01256c0495701254c0392f00e4ac0392700e48c0a85f02616c0985702a14c0382f00e0ac0382700e08c0481f01206c0481701204c0ab5f026d6c09b5702ad4c0395f00e56c0395700e54c0393f00e4ec0393700e4cc0d85f02616c0985703614c0a83f02a0ec0a83702a0cc0381f00e06c0381700e04c03a5f00e96c03a5700e94c0c95f02656c0995703254c0392f00e4ac0392700e48c0885f02216c0885702214c0884500e0bc0382b00e09c0382302207c0881b02205c0881301b1aa4446200e9bc03a6b00e99c03a6300e93403a310365bc0996b02659c0d9630365364314c0125064214000e4bc0392b00e49c0392302a1bc0986b02619c0a86302a1364104c0221064004000e0bc0382b00e09c0382302a07c0a81b02a05c0a813 17 131071 7 127 11 2047 22 4194303
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x81aa1e64179011e40076459ae56637056bc452d05244e42accec3d336f4bc232f000ba8328eb8922323e148c862124069b619c146406190005d0e10ad422c000cfc0300004100002 0xdc5f03715c0db5b036d4c0db4b03697c0da5b03695c0da5303692c0da4700e8fc04a3300e57c0595b00e55c0595301652c0394700e4fc0d93e0164cc0593200e4bc0792e00e49c059230164880b85b02e14c0b84b0361280d84602e0cc0d82e02e0ac0b8230360880381b01604c0dd6f03759c0dc6b03718c0dc5b036dbc07b6b036d9c07b6301ed6c0db57012d3c04b4e012d3403a6f0169ac03a6701698c05a5b00e95c03a4f03693805a4301690803a3f01e8f803a3d0168ec03a3700e8d405a330168c80496f03e5b80496b01259c049630125880495b012568049570365580494f01250c049370364d8049359f84d00492f0164b80492d02e1ac0b86302e16c0d85a0361580b84302e0ec0783300e0ac0582301206c0a81901204c0481101b1d27b468012da004b600371ba7b4620371680dc56012db804b62036d680db56036d380fb4d00e8f405a3900e8d405a310124f4049390124d4049310361680d8560220e4088310135bc04d6e0135b409c6f01b19c0fc5f03f1740fc5706f1540db6f01adac06b679f0d8c0db5f03ed6e7a359036d5c0fb5303ed440db4b036d1c03a6f0169ac05a6900e99c05a6301698403a5f00e97405a5b01696403a5700e95405a5301694405a4b00e91c03a3f03e8f805a3b00e8dc05a330168c80496f0125ac0496901259c049630125840495f0125740495b00e564049570125540395300e5440494b01251c0493f03e4f80493b0124dc049330124c80492f00e4ac0392a00e49c0392601248c0686b02e18c0b85b0221640b8530221440b84b0461281b84602e0ec0b83300e0ac0582301206c048130375bc0fd6e0275ac06d6a02759c06d6603758c0dd620131780db6f026dac09b67036d8c0db5f036d6c0db59036d5c0db53036d4403a6f0169ac03a6701698c05a5b01696405a4900e8fc0da3e0168ec03a370168cc05a320125bc0496b01259c0496300e56c039590125240493f0364f80493b0124dc049330124c80492f0124b40392b00e4a80392700e498049250261ac0b86302e16c0885902e14c088515e01100b83b02e0cc0382b01608c0481b01204c0dd6f03759c0dc6b03718c0dc5b036dbc0db6e036dac06b6a036d9c06b66036d8c0fb62036d6c0db5a036d5c0db56012d3c04b4e012d3403a6f0169ac03a6701698c05a5b00e95c03a4f01692405a4301690403a3f0168ec05a390168cc05a310125bc0496b01259c0496301256c0495701253c0494901250c049410124fc0493b00e4e40393300e4c40492f00e4ac0392701248c0b86b02e18c0b85b0361680d85602e10c0b83b0220e40b8330220c40382b01608c0481b01204c1bd6f06f59c0ac6f02b1ac0ac6702b18c0ac5b02b15c03b6f016dac03b67016d8c05b5b00ed5c03b4f02ad3805b4b00ed1c05b43016d0804a6f0129ac04a6701298c04a5b01295c04a4f02a93804a4b01291c04a4301290804a3f0128f403a3b00e8e803a3700e8d804a35022568059320124880886f0621b80886b01a1a80886701a198088630221880885b022168088570621580884f02a1380884b02211c08843022108058330160c80382300e0880481da155be845670371be8346b03719e8046303716c0dc5700edbc05b6b00ed9c05b63016d6c03b5700ed3e7f34e016d2c03b47016d0c05b420129bc04a6b01299c04a6301296c04a5701293e7d24e01292c04a4701290c04a420128fc04a3d00e8ec03a3a00e8dc03a360128d40496f9e45b80496b0125a80496701a598049630125880495b012568049579e05580494f9dc5380494b01251c049430125080493f0164f80493d00e4bc0392e00e4b40b86b02e18c0b85b8701697705602e12c0b84300e0ec058330120ac0482301206e7601901204c0481101b5bc06d6701b1ac06c6a01b19809c5b026d6c09b5a026d5c09b5601ad3c06b4e01ad3406a6f01a9ac06a6701a98c09a5b02695c0aa4f02a90c0aa3f00e8f40aa3b0168e40aa3700e8d40aa330168c40696f01a5ac0696701a58c0995b02655c0a94f02a50c0a93f01e4f40a93b0124e40a93701e4d40a9330124c40b92f0324ac1192702e48c0686202616806d6f01b59c06c6f01b1ac06c6701b18c09c5b02715c06b6f01adac06b6701ad8c09b5b026d5c0fb4f02ad2c0ab4702ed0c04a6301298807a5b02696807a5701e95807a4f01e93807a4b01e91c07a4303290807a3f0168f807a3b00e8e807a3700e8d807a330168c80496b01a5a80696701a5980496301256c0795701e53c0794e01252c0794701250c0c94201e4fc0493b0324e80793701e4d80493301a4bc0692e01a4b40985a01b5bc06d6701b1bc06c6b01b19c06c6302716c09c5701adbc06b6b01ad9c06b63026d6c09b57046d3c0ab4b02ad1c0bb4301a9bc06a6b01a99c06a6302696c09a5704693c0aa4b02a91c0ca4302e8fc0ca3b0468dc0ba3301a5880995a01a16c0685a01a15c0985601a13e7404e01a12c0684701a10c0684201a0fc0583e01a0ec0383a01a0dc0383601a0cc0583201a0bc0482e01a0ac0682a01a09e7302601a08c0482201a07406d7a01b5d809c6a02719806c5e01b17403b4d016d2403b45016d0411a4d01292411a450129040697a0265a80a95202a5280894802a4c80986a0261980a85e02a1766805c02a1540583e00e0e8038360160c80482e02a0a81e8260120880681d02ad927035c022d3009e7e01b5e806d760271f806c7a01b1d809c7200ed3405b4900ed1405b4104693404a4904691404a4101a5e80a95202a5080894002a4c80a85e02a1766705c02a1540a8529bc1380a84d9941300a84a022124088480361180a8450361100a842022104088400160f80383a00e0d8058320120b80a82a03a0980482201a07409d7e0235b80ac6902b1840ac5500edb405b6900ed9405b610329b404a6903299404a6101a5e80696a01a5a008958022508089320221640885802a1380884a02a1180884202e0f80883a02e0d8088320320b80882a0320980882201a0740681c02b1b26646002ad500a85801a0c26646802b1900ac54022d500a8580220e009d6e026db80ab55022d500ab4e998d3403a3d0168e403a350168c40793d0124e4079350124c40a83a02a08809c6e02317809b6f01adac06b67026d8c0ab5f9b0d6e6535902ad5e6b3539a8d440ab450269bc06a6b01a99c09a6304697c03a5d02e96c05a5904695c03a5502e94c05a510468fc0aa3b02a8dc0ba330265bc0696b01a59c0996304657c0795d03256c0495904655c0795503254c049510464fc0a93b02a4dc0c93302e4bc0c92b04649c0b92301a1a80685a8641215603232408809b5a026d580985a02a0e80a8220275b80ac55026db809b62022d280a8220275b806b6602ad540ab4e998d3403a3d0168e403a350168c40793d0124e4079350124c40a8220275bc06d6702b1b80ac639a11880ac5b99d1680ac5602ad6e6535a02ad5c0ab56022d3c08b4e022d3411a6f01a9ac06a6702e98c0ba5b04695c0aa4f02a90c0aa3f00e8f40aa3b0168e40aa3700e8d40aa330168c41196f01a5ac0696703258c0c95b04655c0a94f02a50c0a93f01e4f40a93b0124e40a93701e4d40a9330124c40b92f0324ac1192702e48c0a85a02a08809d6f01b59c0ac6f01b1ac06c6707b18c0ec5b02b15c0fb6f01adac06b6702ed8c0bb5b03ad5c0fb4f02ad2c0ab4702ed0c04a6b0129a807a5b03296807a5701e95807a4f01e93807a4b01e91c07a4303290807a3f0168f807a3b00e8e807a3700e8d807a330168c80796f01e5b80496b01258c0c96201256c0c95a01e55c0795601e53c0494b02a5280794701e5180494301e4fc0793e0124ec079370124cc0b93201e4bc0792e01e4b40c85a0320c809d6f01b59c0ac6f01b1ac06c679c518e6e45b02b15c11b6f01adac06b6702ed8c0bb5b046d5c11b4f02ad2c0ab4702ed0c11a6f01a9ac06a6703298c0ca5b04695c11a4f02a92c0aa4703290c0ba3f0328ec11a3702e8cc0696a974569551423204c80885b96816a6d0579a41580a84f9901380884b02a11c088434fc1080b83f0160f80883b00e0e80b83700e0d8088330160c80c82f0120b80882b0c40a80c82798c098088230120880681d02adf26135c022d300a848022d300a830 18 262143 7 127 11 2047 22 4194303
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb344d9a02ca07569d9bdf4d80e6b03348299424ca02630527159340c9a02401b2000900047c0a2238ff247b48b8e99a04eb2bb43eb1c0bcae643c361d418e80440680040 0x379c00db6c01ed92a0354a709029f23800e8d00593800e4d00dd60a74d100393401f5b80dd620131780db6ea70d8807b5a01ed5803a5e00e96407a5200e94403a3d00e8d40696a01a5980795e0365740795501e5480393e00e4f40392a00e4980785902a1440d8390460c40382904608407d6f01f5b807d6b01f59c07d63a8558804c5e036dbc09b6b026d9e9e36301ed7c07b5b01ed5c07b5300e9bc03a6b01a9a803a6700e99803a6300e96c03a5900e92403a3f00e8f803a3b00e8dc03a33a6c8c80396f00e5ac0396700e58c0395f00e5780395b00e5640395301e5480395100e4fc0393b00e4dc0393300e4bc0392e00e4b40986b04618c0785b01e1640785302e1440d83b0460cc0382b00e08c0381b00e064038130460469216ca445528f13ca384b28e2600165a003b7ca60dc29717ca344f2952600165a29245da5115403a6900e98403a5900e9441095a00e5640595800e558039510425280394600e4b80392d0221640885106a1297c04600e0640a8110165629256e03758a9146e00e96403a4900e5640395100e4b80392d0221640885100e0640a8110529b28e260a3d17e8d45705297c14a5b05295c14a5305292c14a4700e57c0395b00e55c0395300e52c1094a00e51c0394600e4bc0a85b02a14c0a84b06a1297b04602a0ac0a82300e06c0381900e04c0a811a655be9656700edbc03b6b00ed9c03b6300ed6c03b5700e9bc03a6b00e99c03a6300e96c10a5a00e95c03a5600e8fc03a3e00e8f69316ea405580393ea304f00392e02a1ac0a86302a16c1a85a5e81580383b00e0cc0382b00e0a40382302a0840b81903ad680eb5600e90403a3900e8c40e95a00e5580393900e4c40392e00e4b40e85a03a158088390220c40381902a0440ec5f03b15c03a5f00e96c03a5700e94c03a4b00e91c03a3100e57c0395b00e55c0395300e52c0b94a00e51c0394600e4bc0392e00e4b40b85f02216c0b85702214c0884b02e1280b84703a1180382f00e0ac0382700e08c0381f00e06c0381900e05c038130220440ed6f03b59e8a46203b16803a6f00e9ac03a6700e98c03a5b00e95c03a4101690003a3100e5bc0396b00e59c0396300e56c0e95a00e55c0395600e5040594000e4bc0392e00e4b40a86b02a18c0a85b03a1680e85602e1068904000e0ac0382300e06c0381900e04c0a8110775bc1dd6702b1bc0ac6b02b19c0ac6302b16c0ac5700edbc03b6b00ed9c03b6300ed6c03b5700ed3c03b4b00ed1c03b4301e9bc04a6b01e99c04a6301296c07a5701e93c04a4b01e91c04a4300e8fc03a3b00e8cc089620225680894200e4e80792a0221bc1286e0221ac0686a02219c0686602218c0886202216c0885a02215c1285602213c0a84e02212c0884702210c0884200e0ec0383a0160ac0582a00e0776156fd7159f5a46fd591af53467d1518f4145bcf115c03b6f00edb803b6b01ada803b6700ed9803b63c74d8803b5bc58d6803b5700ed5803b4f00ed3803b4b00ed1c03b43af0d0803a6f00e9ac03a6700e98c03a5badc96803a5700e95803a4f00e92c03a4700e90c03a3f00e8f803a3d01e5beae16e0125ac0796701258ea716201256ea215a01e55e9a15601e53c0494ba2c52807947a205180494300e4fc0393e0164f40392f00e4b80392b00e4a40392300e488049210461ac1186304616e1d05a5e41581184b04610c0383b00e0e403833a1c0c40382b00e0a4038233280840781b13c0640481303004406d7601b59809c690371840dc5900edb405b6900ed9405b61036d3805b420129b404a6901299404a6103693804a420128f403a3a00e8d804a350265f80497a01a5d8049720265b80496d03e5b00496a0125a404968026598049650265900496201258404960036538049420164f80493d00e4b80392d0261a40b86106e0640481101b5f806d6e01b1e40dc7100edf405b7900edd405b71036d3805b4201a9f804a7d03e9f004a790129d404a720129c404a7003693804a420128f403a3a00e8d804a3501a5f80497d03e5f00497a0125e40497801a5d80497501a5d0049720125c40497001a5b80496a01a59804962036538049420164f80493d00e4b80392d01a1e40b87106e0640481101b5f806d720275a809d6601b1a809c6603717806c5d036d7805b5200ed3405b4900ed1405b4103697804a5201293404a4901291404a410128f403a3a00e8d804a3501a5f80497a01a5d8049720125a8099660365780495201a5380494d01a5300494a0125240494801a5180494503e51004942012504049400164f80493d00e4b80392d0261a80986602e1240684102a06404811036df27b35c012d3004b4c01b5e806d760371a80dc6601b17806c5d036d7805b5200ed3405b4900ed1405b4103697804a5201293404a4901291404a410128f403a3a00e8d804a359f05f80497a01a5d8049720125a80d96603657804952a085380494d03e5300494a01252404948a045180494503e51004942012504049400164f80493d00e4b80392d0361a80d86602e1240b84102a064048110375bc0dd670371ac0dc6303716c03b6f00edac03b6700ed8c03b5b00ed5c03b4f016d3803b4d0129bc04a6b01299c04a6301296c04a5701293c0da4e01290c04a4200e8fc03a3e00e8f403a3b00e8dc04a3500e8cc03a320125bc0f96e0125ac0496701258c0496201256c0495a01255c0d95601253c0494300e4dc039360124d40392f00e4b80392d02e1ac0b86302e16c0d85a0361580b84300e0ec038330120ac0482301206c0a81901204c04811 17 131071 7 127 11 2047 22 4194303
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d024b071feb4ff007dc3bec05d93accc06600b26159300c5886280b0e0d8700b125436aa1a01080a830239111a644c1243bca1dc00e01c6f02291d051f0024c00020000 0xafc5500593c00e4d00a818b191880ec5a016d6803b5600ed3407a6eb149880ea5a01e95803a4d00e8e6c416eb0c5aac0166af85880e95a03a5580394d00e4e80e85a03a1580b84100e0e40583101e0a40a82102a0640a811c555bf11567c3d1bb0d46bc3118f0746203716f0445ac0915803b6f00edac03b6700ed8c03b5bae0d6803b5700ed5803b4f00ed3403b4500ed0f0026fbe89baf626b01a9aaf326701a99aed263b5098ad325bb3c96acd257b1c95803a4f00e93803a4d00e8ec03a3a00e8dc03a3600e8cc0796fabc5b80496b01e59c04963aa85880495ba8c56807957a6c5580794f01e5340794501250c0393f00e4f80393b00e4e40393700e4cc039320124c40592f0164b407927af449805925016490049230461ac1186304616e1e05a5f81581184904610c1184100e0ec0383900e0cc1e8310460ac0882904608c0882101e06c1a81901204c1a811ae4d42bb34800ed1005a4805e9100494801e51003a440371bab946200ed5405b4d016d1406a6a01a99803a4e00e93405a3a0168d80e96e0365880794d01e5140593e0124e4059320124c40592d016498059250164900b84902e1040a8390160c40b81902e0440dc6f0271ac09c67ae918c03b6f00edac06b6a00ed9c03b6600ed8c03b4f00ed3803b4b00ed1c03b43ae0d0805a6f0169ac05a6701698c03a5501693c05a4b01691c05a4300e8fc03a3e0168f40796f03a5b80496b01e59c04963aa45880794f01252c1094a01e51c0e94601250c0393f00e4f80593d0164bc0592e0124ac0492901248c059220124840986b02e18c0b84b02e10c0383b00e0cc0582b0320a4058230160840781b02e0640481302e04405a580169a2b625800e952b22300165a006c740169a2b1240ad08e003a340165a00593800e4d005a580169600696400e4d004d6e0135b407c5d03b156b236eac4d8807b5e01ed480eb4a03ad1807a5a00e96405a5800e95803a5103a92803a4600e8f403a3501a5a80696601e5740795a01e55ab015500e4f80393d00e4a80392602a1640785103a1280e8460460e41183100e0a4118210135bc04d6e0135b409c6f01b19c07c5f01f17407c5703b156b536f01adac06b67accd8c07b5f01ed6c07b5701ed4c0eb4b03ad1c03a6f00e9ac06a6a00e9a403a6700e99803a6300e98403a5f00e96c06a5a00e96405a5800e95c03a5600e94c03a5100e92c03a4700e8fc03a3e00e8ec03a3700e8ceaf23200e5bc0396b00e59c0396300e57c0395b01e568039590165600395700e5580395300e5440394b03a5280394700e5180393f00e4ec0393700e4cc0392f00e4b80392d01a1ac1186301e16c0b85901e14c0785103a12c0e84a03a1181183b0460cc0382b00e08c0381b00e06403813046046ab350ab4d2003b4401692003a4400e910109240371baab4620371680dc56036d6803b5600ed3403b4501a9a806a6600e93803a4d00e8e803a3601e5b80496d0125680d9560125340494500e4f8039320124b410926012494109240361680d8560321240c84100e0e40c83102a0640481101ada803b6600ed380db4200e95403a3e0168f40796e0125b40393e0124f40592e0124880c8290160840b81901204407d6e0271b804c5e036d1406a6a00e99803a5900e92403a3e0368c80395900e5440392e00e4b4088590221440381903204409d6f01b59c0dc6f01b1ac06c67ab118c0dc5b03715c03b6f00edac06b6a00ed9c03b6600ed8c03b5b00ed5c03b4f00ed3803b4b00ed1c03b43aa8d0803a6f00e9ac03a6700e98c03a5baa496803a5700e95803a4f00e92c03a4700e90c03a3f00e8f803a3d0125bc0796e0125b40495b01256804957aa05580494f01252c0494701250c0393f00e4f80493d00e4bc0392e00e4ac0392700e48c0392201a1ac0c86303216c1f85a5f41580c84b03210c0383b00e0cc0382b00e0a4038230320840481b02e06404813012046a4350a98d2003b4401692003a440125200e94400e9100dc6ea9118803b4d00ed1406a6a01a99803a4e00e93403a3a00e8d80e96e012588049550125340494500e4f80393900e4c8049310124b40e9260124940e9240321240c84100e0e40c83102a064048110371bc09c6b02719ea546300edbc03b6b01ada803b6700ed9803b6300ed3c03b4e00ed2c03b4700ed0ea334200e9bc03a6b00e99c03a6300e93c03a4b00e91c03a4300e8fc03a3e00e8f40496f03a5b80496b01259c049630125880495501253c0494b01251c0494300e4fc0393e0124f40392f00e4b80392b00e4a40392300e488049210261ac0c86303212c0c84300e0ec0383300e0ac0382900e08c0c82101206c0b81901204c0481101f1b807c6d026da40db6101a9a803a6600e9640da4a00e92403a3e0368c80394900e5040392e00e4b408849022104038190460469d230 17 131071 7 127 11 2047 22 4194303
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20da4da0ce6ce0ce0c64c60c60b877de7257017006843f53e03453402c42c02a12a00ee0a20a00a00a00a00a0005000 0x2de25400e8d005924b580900e95cb705500593c00e4d00b81804a052da25cb6495003a3402e4901c95cb5c5501893c00e4d00892cb5806012814bb09baeb26dba8976d025aba495ae7255b90952e324eb8493403a3eb7c8f403a3a00e8d803a3500e8d003a320164b6dd12a0124a6db126016494059240124861f05a5fc15ad802a0220a408828b5409808821b20d900ea5c03a4d00492801649006a54b2895003a3401649008828b495bad126e01a9a806a66b4098ac82550369380ea4d00e8f803a3a00e8d803a320164b40d92a0124a40e926016494059240124840882902208403c68b39162c825801e5900e924b2915003a4401e51008848b29182cc56e01b5a806d66b2d58ac9466b2117803b59036d2403a5d00e9540795d01e55408859022146c116400e512c246c00ed82c135000e9b00a860 12 4095 5 31 11 2047 22 4194303
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a41a40a408127e17e076468766164150a5004c24c046346030b3002e12451e31e00e80e00e00a20a00a0081080004 0x796cbdd5baeb56dbfd1b6fe465b31176fd455bf0da6fb36100ed6403b5100e97403a5501e574079550221640885188412982046bc8992ca25400e8d0059240220a2f937c01add2f825cbdc8f2c31340124a005924b08492c1124bd55f003c70bd118003b7cbb09f006a68bc49800797cb0049011870bc89b2f0254ba09b2f0264afc492eb37cbc4dd2ef264bb897005a4c00e91006a3caf84d00492801649011828ba0952ca25400e8d00e924b680a01c82402216220048600112e826cb88932e023c00e8d2de128b70492d9028b5c092e604ab9411ae2254b8095003a3401649018824 12 4095 5 31 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0984507c8f7c80788878807880710f54b94e8c4e014d814b84460b46003a1839813509300a2e832e802e802e011b261a811a010d1a0c020391038000070000 0x2e135cc88d532127cc7c99005a4c00e91004928016490118280275bc06d67ced1bc06c6b01b19f3a463ce516f3545700edbc03b6d00edac03b6700ed9403b6300ed6c03b5700ed3c03b4b00ed1c03b4300e9bc03a6e00e9b73425bc5c96b33257cc095b2f24fca093b2524bc9091f1e243b5090803a3f00e8f803a3b00e8e803a3700e8d803a3300e8c80796f01e5b40496b01a59c0796501258c0495b01e55c0794f01252c0794701250c0393f00e4ec0393700e4cc0592f0164b40492b0124a407927016494049230124840686b04618c1185b88c1698505604612c1184300e0ec038330460ac0882904608c0882101e06c0481300ed7403b5503a9b406a6a01a99809a6500e97406a5a00e95803a5500e9500ea4eb489080795d01e55405b4800ed100ea4cc6c9200ea44b409000494801e51009a6e03a9b719255c6093ad024200e8f803a3a00e8d803a320164b404929016494049210220a408821c715b80dc6f0271ac09c67c6918c03b6f00edac03b6700ed8c03b5500ed3c03b4b00ed1c03b4303a9bc0ea6e0269ac06a6a02699c06a6603a98f1726200e9540ea4f03a9380da4b03691c0ea43b3c90803a3b00e8e80796f0125ac0796701258c0795501e53c0494b01e51c0494300e4fc0393b00e4cc0592f0164b40986b04618c0d84b04610c0383b00e0cc0e82b0220a40e8230220840781b01204f05460c19162ff27c01a9d2cc26c0269a009a64b40982d225801e5b00496001649003a4401e5b2ca25400e8d0059240220a314470c4c9f006a7801a9d312270bf89b006a64b249500797c0125c005924c395b80dc5500ed540db4a00ed1806a6a01a99b10255ac85b80d96201e5540d94a0365180393e00e4e4039320124c40b8590361280d84600e0e40a83102a0640a81100e9130e45cbf09f006a7400e932f724800e91003a4001252007944016d2003b44bec9f006a7400e93006a4800e91003a400125200794400ed129d14461011003a34c1516b0b456ae4d6803b5600ed370a34a00ed1803b45c049b406a6a01a99af426500e93406a4a00e91803a4500e912b116eaac58aa415aa705580794dc2452b0814601e5140393e00e4e4039320124c6c61268881698305602e1240b84100e0e41e83106a0641a81101a99003a44c195b80dc6ec1518803b4d00ed1406a6a01a99ace25500e9340e96e0365880794d0365280d94601e5140393e00e4e4039320124c40e92602e1240b84100e0e41d83103a0640d8110269100d960c0d58803b5d01a9a806a6603a9740e96e0365880795d00e4f80393900e4c80493102e1440383902a0c40a81902a0470147000f182f9278bac9c006a6401e5b2c4124 16 65535 7 127 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x92020125e896c3541d3474d0134049110c64108f833c08ec1284c9822600980260098025049400f583810e002c3041c10002080800200002 0xcf89b806a6a01a99b3626200e8e80e96e0365880393e00e4e4039320124c40592d00e0e40a8310220a40882102a0640a81101b9eb3f6720271e803b7e01ade803b76cd4dc803b6d00edb003b61cf4d8003b41c08d0003a6d00e98403a3e00e8f40e97e0365c80796d0125840393e0164f40392e00e4a4039220124840b86100e0e40a83100e0a40a82102a0640a811bdc9a003a64cb893005b4800ed132d25c00e93003a4001252007944cb09732a24c0369200da44b409000494801e512ca25400e8d0059240220a006e78ce19c33726ccd898331254cac9331936403a9f31925801e5b004960b28d5008838b2914003d6e0271bb1945eca8d6732351cc4d1403a5d00e96403a5500e9440e95e01e5740495901e554099520125440495002216408851c9c962e12500124e32e46ecb518b2c45acad15803b6e00ed8b2a35aca4d5af734eb84d3403a3d00e8e403a3500e8c40793d0124e4079350124c62405a618158088390220c723244c9cd732627cbdc8f003b5c016d42e325cc889000795c01254011850c809532324cb8893320244 14 16383 6 63 11 2047 22 4194303
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9180c566df56ced9a6c5536201a812c91654a026879163c73af38c21ac34d4046a002f0c17010ad16538629c014218a1004f0325c38a5144f0627801184818e80c00000c 0x493801b5b803a6ed7893b1224200e8f803a3a00e8d803a3201a5b806962a605280e94600e4f8039320164b80592d0124a40592501a48804921012480038390760c4088290220840e81907604406d7e01b5b806c79d7d1c403b7e00edf403b7c01ade803b7901ade003b7600edd403b7401adc803b71d74dc003b6e01ada803b6601ad8803b4ec44d0803a7d00e9e403a7500e9c403a3e00e8f40697e01e5f40797c0125e40697501a5c8049710125c00696e01a58a9614a03a5180393e0164f40392e00e4a4039220124840687902e1c4038390760c4038290760840e8190760440db5a00ed5803a6e00e9a803a66bdc9880da5a03695803a3aad85b80d9620365680d95600e4f80393900e4c8049310164b40d85a0361580383902a0c4088290220840a81902a0475867e03759406c7a00edf806b7a00eddb3b37200eda75b36800ed9403b64036d6803b5600ed070f34000e9a403a6503696803a5600e8f803a3dad45f80d9720125a4079650365680d95600e4f80593d00e4b80392900e4880492102e1a40d85a0361580383902a0c40382902a0840a81902a0470e35000ed335934800ed12f734001692003a440125200794401b1b806c6202716809c5600e9b803a6202696809a5600e93af724200e8f803a3a00e8d803a320164b40492901649404921026168098560220a40882101b5f806d720275a809d6601b1a809c66d6117806c5d00edf806b7a00edd806b72026da803b6600ed7b0d35200ed3803b4d00ed3006b4a00ed275734800ed1803b4500ed1006b4200ed0406b400269a803a6600e93403a4900e91403a4100e8f803a3d01a5f8069720265a80996601a5340694a0125240494801a5180794501e5100494100e4f80593d00e4b80392900e488049210261a80986602e1240684100e0e40a83100e0a41e82106a0641a81100edb806b6a00ed9806b6200ed7809b5a00ed5809b5200e97809a5200e8f803a3d01a5b8069620265780995200e4f80593d00e4b80392900e488049210261780985200e0e40a83100e0a40a82102a0640a81101b18809c5a026d6803b5600e9b806a6a00e99803a6202696809a5600e8e803a3901a5b8069620265680995600e4f80393900e4c8049310164b80592d0261680985600e0e40a8310220a40882102a0640a81101b9f409d7dd555f006c6202716803b7d00edf003b71d50dc003b6e01ada803b6601ad8809b5a00ed5803a7d00e9f003a710169c009a5a00e95803a3e00e8f40797d01e5f0049710125c00696e01a5880995a0265580393e0164f40392e00e4a4039220124840b8710461c00985a0261580383902a0c40382902a0840a81902a04403a5400e8d0059240220a003b6cc6cda003b64d48d8003b54c2cd0005a6800e99003a540125a007964a805518905401a94003a44aecd6803b5600e9a803a66c6c96b4f25600e93806a4200e8f803a3a00e8d803a32ad05baad162a9856a9f1560164b40492901649404921898169880560220a408821b808e003a34b784e348134b7cd2003b44bec9f34d264cb497003a4c00e8d2dd148d1c5100592402a0a30a35000ed32df34000e9134a14805a5130935000ed32dd340d2892003a4401e513481540524f003924012d330825001690003a3cd1c8c01693800e4d006d7a01b5db4246ad4519806c5e01b17403b7e01ade803b76ce8dcb1a36a00ed9803b5e00ed670c35200ed470735000ed3803b4d00ed335034a00ed274e34800ed1803b4500ed134c34200ed06d4340ae89a803a6600e9374b24a00e92405a4800e91803a4500e91003a4100e8f803a3dacc5faac172a945aa9e16601e5374914a01252404948d185180794501e5100494100e4f80593d00e4b80392900e488049218941a98706602e1240b84100e0e40a83100e0a41e82106a0641a811c18d400db48b48d030535000ed334334800ed12d034001692003a4401252007944d119f809d7a0275d80dc7e01b1e806c76d091c803b7e01ade803b76ce4dc803b5e00ed640db5200ed470435000ed3803b4d00ed300db4a00ed240db4800ed1803b4500ed100db4200ed06cf34000e93403a4900e91403a4100e8f803a3d03a5f80d97201e5340d94a012524049480365180794501e5100494100e4f80593d00e4b80392900e4880492102e1240b84100e0e40a83100e0a41d82103a0640d81101ade33837000ed734035800ed5336350c0cd0005a5800e9500d97001256007954 17 131071 7 127 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9bc84dc066d033582944d41d0df72efb8077cc38a69ad30c99a5917ac6054a329a164d002620d2f0497014311218010b02830541801f828cf5a4cb610ab812e409000009 0x8d6e0235b77d45ddfd1540ab5902ad4403a5500e8f80aa320125640686a00e168038580221280883200e0880385800e91006c580221437d56e01b5a806d66df158b7b46e0231780ab5902ad440ab4500e97403a3e02a8c8049510125140492d00e4940886a0221880385a0221200883a0220c80382a00e0880481a01204b8256fe0159c0ac6f02b1ac0ac6702b18c0ac5b02b15c03b6f00edac03b6700ed8c03b5b00ed5c03b4f00ed3803b4b00ed1c03b4302ad0804a6f0129ac04a6701298c04a5b01295c04a4f01292c04a4701290c03a3f0128f403a3700e8d403a330225a8089620225680894a0225080393a00e4c80492a0124880886fdf81b80886b01a1a80886701a198088630221880885b02216808857de81580884f02a1380884b02211c088430221080383b00e0e8048230120880381d01b19806c56026d640db51036d2403a5d00e96403a5500e94403a3e0368c80495d012564049550125440492d00e4976e05d022164098550221476c045d9411006c6e01b17806b69036d8403a6d00e9a403a6500e98403a3e0368c80696e0125b40f96c0125a404965012588049610125800492d00e4977706d01a1a40686502218406c6e01b18809c5a02715806b5a026d580ab4e01ad3403a4e02a90803a3d00e8e403a3500e8c40493d0124e4049350124c40492d00e4940985a0261580683d0220e40a83501a0c406c6a01b1980db5a036d5806b4e01ad3403a4e02a90803a3d00e8e403a3500e8c40493d0124e4049350124c40492d00e4940a85a0361580a83d0220e40a8350220c40db4f036d1c0aa4b02a90c0aa3b01e53c0794b01e51c0794301e4ec0793700e4bc0392302a13c0884b02a11c088430220ec0a83a02a0dc0d83602a0bc0882301607c0581b01604c0dc5f03715c0ab5b02ad4c0ab4b01697c05a5b01695c05a5301692c05a4700e8fc03a3e00e8f40495f01256c0495701254c0494b01251c0493f0124cc0492f0124b40492b0124a80492701649804925dcc4900492302a17c0885b02a15c0885302212c0a84a02a11c0d84602a0fc088330160ac0582701608c0481f01206c04813da411008d6e0235b76e45ddc51540ab5902ad4403a5d00e95403a3e02a8c8049590125440492d00e4940686a0221a4068660221840685601a1540884adac1180a83e0220c80382201b5b806d6d0271b406c6501ada40ab6100e9b403a6500e8f80aa320125a4049610124b40392501a1b80886d01a1780685901a148088510221280984601692003a4402619006c5802214369354db95b806d6a01b59b6d562db11b808c5e02ad640ab5102ad1403a5d00e95403a3e02a8c804959012544049450124b403925dac1b80886a026198088620221240884802a0f80883a02a0d80883200e0a80382600e0880481e01206804812da4d5009d64d991b008b480164e003934026d6766351022d2408b4100e4b80d9220121340484501207403815da117c09c5b02715f67453d94d7808b4e02a97c09a5b02695c0da5302a93c0da4b02a91c0da4302a8d40395f00e56c0395700e54c0394f00e51c0394300e4bc0392e00e4ac0392700e48c0d92201217c0485b01215c0485301213c0484b01210c048350120bc0482b01209c0482300e07c0481d00e05c0381500e04f7845fdd915c0ab5fdd4d6c0ab57dd0d4c0db4b02ad1c03a5f00e96c03a5700e94c03a4b00e91c03a3f00e8f803a3b00e8dc03a33dc88c80495f01256c0495701254c0494b01251c0493f0124ec049370124cc0392f0124b40392b00e49c0392500e48f7005f02216f6f05702214c0884b8a412b6a047d901180a83f0220ec0a8370220cc0382b00e09c0382301207c0481b01204f9856fe5d59c0dc6fe591ac0dc67e4918c0dc5b03715c03b6f00edac03b6700ed8c03b5b00ed5c03b4f00ed3803b4b00ed1c03b43e40d0804a6fe389b804a6b01299c04a6301298804a5b01296804a57e3495804a4f01292c04a4a01291f8a24601290c03a3f00e8f804a3d00e8dc03a3500e8cc03a3200e5bf8516e00e5ac0396a00e59c0696600e58c0396200e56c0395a00e55f8415600e53f8314e00e52c0394700e50c0394200e4dc0393600e4d40392f0124b80392d0321ac0c86303216e2705a6281580c84b03210c0383b00e0cc0482b1400a4048230120840381b00e06b79019d8c0600381600e04c0381101b5d806d660271a742461d1116403b7e01ade803b76026dc803b6e00edb403b6c026da803b69026da003b6600ed9403b64026d8803b61c5cd8003b59c70d6003b4ec54d0803a6d00e9a403a6500e98403a3e00e8f40997e0265c80996e01e5b40796c0125a407965026588049610125829914a03a5180393e0164f40392e00e4a4039220124840986902e184038390760c4038290760840e8190760471435000ed336034800ed131234001692003a4401252007944 17 131071 7 127 11 2047 22 4194303
def cc_33_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8860e210187a15fe4177afdb6d0666e97d39573055b035601957814e0fd24a740320ff0336928bb3e2cc40a22224090861420c1883001e0584f520befc08ce0141c0481002200001 0x529b005a60a3c4901496c0529f005a70e745f004970a344939e56fe7159c10c6b04318c0dc5b00edbc05b6b00ed9c05b63016d6c05b5a00ed5c14b5600ed3c05b430169bc14a6e0169ac05a6701698c05a6201696c05a5a01695c14a5601693c05a430128fc04a3e0128f40496f0125ac0496701258c0495b01255c0494f01e5380494d0124fc0393b00e4e80393700e4d80493301249c059260124968c12402e1ac0b86302e16c1a85a6341580b84300e0ec0c8390160cc058310160ac0a82901608c0582101206c048130775bc1dd6702b1bc0ac6b02b19c0ac6302b16c0ac5700edbc05b6b00ed9c05b63016d6c03b5700ed3c05b4b00ed1c05b4301e9bc04a6b01e99c04a6301296c07a5701e93c0aa4e01292c07a4701290c0aa4200e8ec03a3a00e8dc03a360128cc0896a022568089420164c80792a0221bc1286e0221ac0686a02219c0686602218c0886202216c0885a02215c1285602213c0a84e02212c0884702210c088420120cc0483200e0ac0382a016077c056fef959c10c6fef51ac10c67ee118fb545b04315c03b6f016dac03b67016d8c05b5b016d6803b57ec4d5803b4f016d2c03b47016d0c05a6fe9c9b805a6b0169a805a6701a99805a6301698805a5b01696805a57e9095805a4fe8493805a4b01691c05a4301690804a3f0128f804a3d01e5bc0496b01e59c0496301256c0795701e53f9f14e01252c0794701250f9b14200e4ec0393a0124e40393700e4d8049330124c40392700e4980392502e1ac0b86302e16e2a05a6301580b84b02e10c0383b3f40e4058330160c40582be680a4058230160840781b01204c06d7601b59809c690371840dc5900edb403b6900ed9403b6100ed380db420269f804a720269b804a6d03e9b004a6901299404a6201298404a600129280da4600e8f804a3d00e8d403a320265f80397a01a5d8039720265b80396d05a5b00396a00e5a403968026598039650265900396200e584039600365380394200e4d8039350124b80392d0261a40b86106e0a40482100e06b82019de00600381600e04406d7e01b5b806c790371c403b7d00ede403b7500edc403b4e036d0806a7e0129f40fa7c0129e404a750129c804a710129c006a6e01298804a4a03691803a3e0128f403a3500e8c80697e00e5f41697c00e5e80397900e5e00697600e5d40697400e5c80397100e5c00696e00e5a80696600e5880d94e00e5080393600e4d40492e00e4b40687902e1c41b8290120840381ae000677601800e0580381101b5f806d720275a809d6601b1a809c6603717806c5d00ed780db5200ed3403b4900ed1403b4101a9f804a720129a809a6601293404a4a01292404a4801a91804a4503e91004a4100e8f804a3d00e8d403a3201a5f80397a01a5d80397200e5a8099660365780395201a5380394d01a5300394a00e5240394801a5180394505a5100394200e5040394000e4d8039350124b80392d0261a80986602e1240684106a0a40482100e0680a819dd40600381600e04404b4c05a4f003930036df38735c00ed300494805a5100493800ed3006d7a01b5d80dc6a03719806c5e01b17403b5e036d4803b4d00ed2403b4500ed078f27e0129c804a6a03699804a4d01292804a49012923952460129140fa4401290403a3e0128f403a3500e8cb8817e00e5e80697600e5c80396a0365980d95e00e54b9414e00e5341694c00e5280394900e5239314600e5141694400e5080394100e5000393600e4d40492e00e4b40d86a0361980b84902e1041a8290120840381a02a0677401800e0580381103717c0dc57036d6c0db53036d2c07a5f01e96c07a5701e94c07a4b01e91c03a3f00e8cc0395f00e56c0395700e54c0394b00e528039470365180393f00e4cc0392f02e16c0b85302e12c0d84a0361180b83301e0ac0782300e06c0381a02a0677301800e0580381300e0440dd6f03759c0dc6b03718c0dc5b016dbc05b6b016d9c05b63016d6c05b5700ed3c03b4e00ed3404a6f05a9b804a6b01299c04a6301298804a5b01296804a5703695804a4f01290c04a3f0128f404a3b0128e804a370168d804a35e448d004a3300e5bc1696e00e5ac0396700e58c0396200e56c0395a00e55c0d95600e53c0394300e4dc0593600e4d40392f0124b80392d02e1ac0b86302e16c0d85a0361580b8430160ec058330120ac0b82901208c0482100e06c0381a02a0677201800e0580381300e04406c7400e4e0169340135bc04d6e0135b409c6f01b19c07c5f03f1740ec5706f1540db6f01adac06b67e3cd8c07b5f03ed6c0db5701ed4c0db4b036d1c03a6f00e9ac03a6700e98c03a5f00e96c03a5900e95c03a5300e94403a4b00e91c03a3f00e8f803a3b00e8dc03a3305a8c80396f00e5ac0396a00e59c0696600e58c0395703e5580395500e52c0394700e4fc1693e00e4ec0393700e4cc0393200e49c0392600e4940686b03218c0c85b02e1640785302e1440c84b0461281b8460320ec0c83300e0ac0382300e06c0381a00e0580381301f5bc0fd6e0275ac07d6703758c0dd620131780db6f026dac09b67036d8c0db5f01ed6c07b57036d4c03a6f00e9ac03a6700e98c03a5b00e96403a5700e94c03a5100e8fc03a3e00e8ec03a3700e8cc0da3200e5bc0396b00e5a80396701a5980396300e57c0d95e00e5740393f0364f80393b00e4dc0393300e4c80392700e498039250261ac0c86301e16c0b85903214c0b8510320ec0c83300e0ac0382300e06c0381a00e05803813036d680db5600e8e403a3100e5b40396500e4f40393500e498039250361680d8560220e40883100e0680381603717c0dc5700e97c03a5b00e95c03a5300e92c03a4700e57c0395b00e55c0395300e52c0394700e49c0392600e4940b85f02216c0b85702214c0884b02e1280b8470361180382f00e0ac0382700e08c0381b00e0680381700e058038130375bc0dd67e311880dc5a00e9bc03a6b00e99c03a6300e96c03a5700e90405a4000e5bc0396b00e59c0396300e56c0395700e5367e14c00e49c0392600e4940a86b02a18c0a85b0361680d85602e1078b04000e0ac0382300e06c0381a00e0580381300f5a416c6e0271780db69036d8403a6d00e9a403a6500e98403a3e0368c80996e0125b40696c0125a404965012588049610221a40886101b1d38746800eda003b600124e00f9340371bb874620371680dc5600edb803b62036d680db56036d3816b4d00e8f403a3900e8d403a310124f4049390124d4049310361680d8560220e40883100f5bc03d6e00f5b409c6f01b19c16c5f05b17416c57e251540db6f01adac06b67e20d8c0db5f05ad6f86359036d5c16b5305ad440db4b036d1c03a6f00e9b403a6b00e99c03a6500e98c03a5f00e97403a5b00e96403a5700e95403a5300e94403a4b00e91c03a3f00e8f803a3b00e8dc03a3305a8c80496f0125ac0496901259c049630125840495f0125740495b01256404957012554049530125440494b01251c0493f0124ec049370124cc0392f00e4ac0392700e48c0686b03218c0c85b0221640c8530221440c84b05a128208460320ec0c83300e0ac0382301206c048130375bc16d6e0275ac06d6a02759c06d6603758c0dd6200f1780db6f026dac09b67036d8c0db5f036d6c0db59036d5c0db53036d4403a6f00e9ac03a6700e98c03a5700e95403a4500e8fc03a3e00e8ec03a3700e8cc0da320125bc0496b01259c0496301256c049590125240493f0124ec049370124cc0392f0124b40392700e494039230261ac0c86303216c0d85a022166290580361580c8530221440c83b0320cc0382b00e08c0481b01204c0dd6f03759c0dc6b03718c0dc5b036dbc0db6e036dac06b6a036d9c06b66036d8c16b62036d6c0db5a036d5c0db5600ed3c03b4e00ed3403a6f00e9ac03a6700e98c03a5b00e95c03a4f00e93403a4500e90c03a3f00e8f403a3700e8d403a330125bc1696e0125ac0496701258c0496201256c0495a01255c0d95601253c0494901250c049410124fc0493b0124e8049390124e0049330124c40392f00e4b80392b00e49c0392300e4880c86b03218c0c85b0361680d85603210c0c83b0220e40c8330220c40382b00e08c0481b05a06404813012044089680225837d06c0221a0098640221837b05400e1a00fa7c0129c0069780225c38107c01a1e0068740221c008868 18 262143 7 127 11 2047 22 4194303
def cc_33_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e99484e2371719848b4345805f274f9007b03376c5bb00dd806d82af8e97c00b3165842ac2016100a59652c029209440a78543bc09d01cac78540428830b12846240046 0x1b5f806d6e01b1e7bf47100edf405b7900edd405b7101a9f805a7d0529f005a7a0169e405a7801a9d805a7501a9d005a720169c405a7001a9b805a6a01a99805a62e8893805a420128f804a3d01a5f80797d01e5f00497901a5d4069720125c40497003a53b9c14200e4e80493900e4d80493100e4980392501a1e40b87106e0e4058310760a40582101b5f806d720275a809d6601b1a809c6604317806c5d016da809b6600ed3405b4900ed1405b4101a9f805a7a01a9d805a720169a809a6604297805a5201a93805a4d01a93005a4a01692405a4801a91805a4505291005a4201690405a400128f804a3d0425781095201a5340494901e5140494100e4e80493900e4d80493100e498039250261a80986602e1240684106a0e40583102a0a405821016da003b64eccd5014a6c0169a014a64016983a625401e5b00496064815005b4c0528f005a3006a10010b7ceb4d7005b4c01692014a440128e005b4c01b5e806d76ed91abbc46601b17806c5d016dabb236600ed3405b4a016d2405b48eecd1803b4500ed1005b41eb89f805a7a01a9d805a720169aba526604297805a52ee893805a4d05293005a4a01692405a48ee491805a4505291005a4201690405a400128f804a3d0425781095201e5340494901e5140494100e4e80493900e4d80493100e4980392506a1a99106602e1240b84106a0e40583102a0a405821016d2003b4405293005a4805291005a40edd9f809d7a0275d80dc7e01b1e806c76ed91c803b4d016d2403b45016d07a827e0169e806a760169c80da5e0169480da4e01693414a4c01692805a490169200da460169140da4401690805a4101690004a3e0128f40d95e0365480794d012524079450125040393a0124e4039360124c40392600e4940b84902e1041a8390160c40a829016087b436c00ed93b33540168e014a3400f5bc03d6b00f59c03d6300f1780db6f026dac09b67ec8d8c03b5f00ed6c03b5700ed4c05a6f0169ac05a6a01699c06a6601698c03a5f00e97805a5d0168fc14a3e0168ec05a370168cc05a3201e5bc0496b01e59c0496300e56c0395900e55c039530125440793f03a4f80493b01e4dc049330524c80392700e498039250261ac0b86300e16c0385900e14c0b85102e0ec0b8330160ac0582301e06c048130175a414c6e02717ba9369ec0d8403a6d0169a403a650169840e96e01e5b40496901e594099620125840496003a4f81493200e4a8039260221a408861eb51a005b68016d8005a3800e8d010c6eeb518baa45a04315805b6e016d8ba935aeb0d5810b4e052d3403a3d0168e403a350168c40793d0124e4079350124c41a85a640158088390220c40493801e4d3aa468036db3a9368036d9014b600175bc05d6e0175b409c6f01b19c14c5f05317414c57ebd15410b6f01adac06b67eb8d8c10b5f052d6fab359042d5c14b53052d47a834b042d1c03a6f0169ac05a6900e99c05a6301698403a5f00e97405a5b01296403a5700e95404a5301294405a4b00e91c03a3f0168ec03a370168cc0796f01e5b40496b01a59c0796501258c0395f00e5740495b0125640795700e554049530125440494b01e51c0793fe804f80493b01e4dc049330524c80592f00e4ac0392a00e49c0392601248c0686b02e18c0b85b0221640b8530221440b84b07e1298f04602e0ec0b83300e0ac0582301e06c048130171400eb6c052da014b6403ad83a63540168e003a3403b5bc14d6e0275ac06d6a02759c06d6603b58c0ed620171780db6f026dac09b67e94d8c0db5f03ad6c14b59036d5c0eb5303ad4403a6f0169ac03a6701698c04a5b01296405a4900e8fc05a3b00e8dc05a3301e5bc0496b01e59c0496300e55c0395501e5140793f03a4f80493b01e4dc049330524c80392b00e4a80392700e498049230261ac0b86302e16c0885902e14c0885102e0ec0b83300e0ac0582301e06c04813042db009b68026d9014b60042df006b7801add014b7001e5f004970e8d5bfa25670431ac10c6303716c10b6f042db810b6b01ada810b6701ad9810b63052d8810b5b052d6810b57042d5805b4f016d3805b4d00e9bc05a6b00e99c05a6301696c05a5a00e95c14a5600e93c05a4901690c05a4100e8fc05a3b0128e404a330128c40796f0125ac0796701258c0495b01e55c0794f01e5340794501250c0393f00e4f40793700e4d4049330164bc0392b0124a40392701248c0492102e1ac0b86302e16c1a85a6381580b84302e0ec0883902e0cc0883100e0ac1482901608c0582101e06c048130175b805d6d03b1740ec5501e97407a550128f804a3d0165a4059610125640495100e4b4039250221640885103a1280e84603b5bc0ed670431ac10c6303716c07b6f01edac07b6701ed8c07b5b01ed5c04b4f012d3804b4d00e9bc05a6b00e99c05a6301696c05a5a00e95c0ea5600e93c05a4300e8fc03a3d0168ec05a3a00e8dc07a3600e8d405a330165bfa016e0165ac0596701658c0596201656c0595a01655c0e95601653c0594d0165140594300e4fc0393d0164dc039350164cc0492f0124b80492d02e1ac0b86302e16c0e85a03a1580b84301e0ec0783300e0ac0f82901608c0582101606c0a81901604c05811 17 131071 7 127 11 2047 22 4194303
def cc_33_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xef10ef00ed83ea86e805e604e306e281e280de88bc45bc00b48fad0fad00ac81aa05913272bd6f866f016b876b01631062816280620159123f341bc7042f0008 0x3631009c5a0096c4026d6804dab007b4d00747a0168e401d1a805a3100929a0124f404c2d0098560110720220c403e3400db7c7ba268016da001db2003a6c0094d000e99002530014b6c00b6c000e9900249400692400b6d0052d900a53e003a6c00b6d000ed900bd36005a6802f4c801698004430003b6c00b6c0bb09b002d343d726400b4c00124a1eb092004d6f009adc0135b404e37beb46d00d8cefa9195f422fbd245d7cc8aef95154035b5be43697c66c6f84d85ef9adbde3597b86a601ed4406da5814a6f00d4d601a99ded931814a5f0074baf6896c02d2c814a570074aaf6494c02d28bd824b02948e0528fdea91980496f0092d60125a4024b38049630092c201257c024ae80495b0092ae012554024a580494700927e0124cc0249780492b00924e01248c0343580c8630190b6022164064298088510190968b0128ca02300c83301905603208c0240d804813013adc0375b4036333d345600f6b201ed4406da4803a5d00b4b200e95402d2880495d0092aa02216404428806c6e0098d201318802630804c6000d8bc01b1640362900dc5100d6d2036d84034b70049690092c40125840262800da6c00b4d0f4099002d303cf25401badef495b804eb5806d6a013ace01b59806eb180dd627a28cc01317804db580db6301b6b601ed6406da4814a6f0134d602699de713180da5f0074ba03696c02d2c80da570074aa03694c02d2880da3f01b4660125bc024b58049670092c60125240249f80492f00925601249c0249180986b0190c603216c0442c80c8530110a20320cc0641580c82300903601204c06eb780dd6700f6de036db803db5806b6a00f6ce01ad9803db1807b6200f6b601ed6803dab80db5600969a03e9bc07d3580fa6701f4c603696c06d2b807a3f00747a01e8ec02d1c807a3700746a01e8cc02d1880496f00f2dc0125ac024b38049630092c401256c024ad00495700f2ac0125040249780792e00925601249c024918049220150d602a18c0542d80d85a01b0ac01e0ec0441c80783300f06202a0ac0541180481b00f03201204c0240880896878c0d80221a004c320088607880a80121a008d3e004a7000d2f0f281f00343c0068740110e00221a0046b7008d6d78c8baf21154055ac803a5d00b4b200e95402d2880495900d0d40121680242c00884a0110640220880242c006c5878cadc01b5a8036b33c55627888dc023178055a8803a5d00b4b200e95402d288049510110d401216804424008832011044012049e5ab7bc95670158d602b18c0562d80bb6f0176d602ed9c05db180bb5b0176ae02ad3c055a1804a6f0094d601299c02531804a5b0094ae01293c0251f804a3b00946e0128cc044b500895a0112840224c80249100886f78e0dc0221ac0343500886700d0cc02218c0443100885b0110b402215de182b00884300f0840220fc02c1f00883b0070740220dc01c1b00883300b06401207606ab7c0a5678108d700d18c06e2d814b6f8006d6052d9dfd9b1bfa35b0296ae052d3dfa1a1804a6f7dc4dc0129ac02533804a630094c401296c0252d004a577d84ac01293c02526804a4500947ee6c8f80251d804a370094660128c8024b7bd416e0092d60125a8024b38069660092c6012588024ad80495a0092aef34558024a7bcc14e00929a0124fc02c9f00493b0072740124dc01c9b0049330092640321ac0643180c85b4560b464c1580642180c83b0190660120ac2881480482300904201206de100c80481300902201b5d8036b3009c6976c8c2edd16401db6805b690076ca016d8404d3f005a7a00d4ec0169c804d37005a6d0294d80169a802d34805a680134cc01699404d32005a6200b4c2016981d1927005a4200947c0128f403cb680496900f2ca012584074a739e1420072740124e401c9b00493100724c00e49404c3480b8610370720160c40ec1480582100b69000ed100a526005a4802948801690003ca6004940 16 65535 7 127 11 2047 23 8388607
def cc_33_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc07fc00ec20cd3eaebdac05ac00a906a8819b1b7846708f6f036d836d806511463e3e8f253321081b8b1b011983198017050e12098907050700018b01800003 0x7a6c012983ff16c0125a3d0164012583cf154016da806b66042d3805b4200e9b804a6a01299803a62ff496bd025601e93805a420168f803a3a00e8d804a3205a5b804962012568169560164f8049320164b80492d0124940492205a168208560220a40882102e0640481100f1f405c7a01b1d803c7504317805c5200edf803b7d016dabfe366042d7805b52016d3805b4d05a9f804a720129a816a6601297404a5501693804a420168f804a3d0168f004a390128d404a320128c404a30f6c5f80497a01a5d8049720125abce16603e5780495d0165380394a00e518049420164f80493d0164f00493a0124e4049380164d804935ff04d0049320124c40493005a1a82086602a0e40583102e0a40482102e064048110171e809c7600f1940dc5e0171481bb7e016de806b76016dc803b65036d7805b5205a9f804a7201297404a5501693804a4d01693004a4501290805a3e0128f405a3c0128e404a350128c804a310128c3d817e0125e8069760125c80d95e0125740594e0125340594c00e52803946012514039440125080593e0124f40593c0124e8049390124e0059360124d4179340124c8049310124c00a8390160c40b8290120840b81901204403b540129000697401a5500393401e9b004a60bb05b004968fe05900396004249005b5a036d5807a6efd89880da5a01e95804a39f585b80496a01a598049620125680d9560125340593e00e4e80493201e4b80492d0361680d85602a0e40583101e0a40882102a06404811fe55c80dd6a0531f805c720171a80dc6600f177f737e016de806b76016dc805b6a036d9803b5d05a9f804a720129a80da6601297405a4e01292404a4201290404a400128f404a3a0128e404a380168d804a35fd48d004a31f545f80497a01a5d8049720125a80d9660125740594e0125340594c00e52803946012514039440125080593e0124f40593c00e4e80393900e4e0039360124d4039340124c8049310124c00d86a0361980b85102a1240584102a0e40583102a0a40482102a064048110135a407c6e02717805a6901698404965012568069560125140793e0124f40392a00e49808869022184069740124e006934fc05900794c01a4f004d6a01359804c6e0131b404c5e01ed340eb4501a96406a51fc092407a4100e5740395501e5340f94503a0e80e8360135bc04d6e0135b409c6f01b19c07c5ffb51740ec57fcd15406b6bfc8d8ff135b01ed4c0db4b03e9bc06a6b01a99c16a6301e97c0fa5b0169640fa5701e94c05a5105a92c0fa4703e8fc16a330125bc0496b0125a80496701a5980496301255fef1560125540494b01251c0493f01e4f80493d0124bc0492b00e4a80492700e4980492301a1ac0c86303216c0a85901e14c0a85103212e2d04a6541180c8330320ac0c82301206c048130275b807d6d01f15805a590169440496a01a598079560125540793e0124f40392a00e4980885901e14407d6ffb55b809d6b01f59c0dd6303758804c5e026dac0db6301ed6c0fa6f0269ac09a6705a98c0da5f01e96c05a5901e95c0da530169440da3f0368cc0496f0125ac0496a01259c0696601258c0495f0365780495d0124fc0793e0124f40492f0124ac0392a01249c0392601248c0986b03218c0785b02a1640c85302a1440c8330320ac0c82301206c048130135abe746601b15809b59036d440db490125640495101b5b80dd6d01b1bbe945e01ada40db6101a5b8049690125880496101258004c6c0375f3e9474f4d19004e78f9d1b3d345c01a5f0049700135a7d346e02717809b69036d8403a6d0169a403a650169840996e0125b40696c0125a404965012588049610221a408861036d9806b6501ad6809b5601ad34049390124c40985a02615806c7801b1a004b680124e3dd134f811a804b6a036d680db5601ad340493a0124e7e21360124c40d85a03615be047001f18004b70 16 65535 7 127 11 2047 22 4194303
def cc_33_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xca9be3e2f1f01880fb857daa32c521551ba7075144a6d3b1e318b0843051fc38eca36c542f4dd6726aa13471c21840d17666842f0897800b70a3e3b180e0847800840000 0x9d6f00dacf084d6e0d9ad42035783e6ac03e9bc03535806a670214c604296c07d2b80fa3f00747a0428ec02d1c80fa3700746a0428cc02d1880796f00f2da0125ac034b38079650092c601256c03cab80793f00f27a0124ec0249c80793700f26a0124cc0249880792f009256e304a803c93a8a12600924601a1ac0543180a85b4660b46681580541d8088390150660220c40541580a82300f03601204c06db6806b6a00d6cc026d94035ad00795d00f2aa0364a80749300d83e01b064026db806db6c1c35500747a0168e401d1a805a3100f27a0124e403c9a80493101b25403a4980441c80883183aadc036dbc06db7009b6b00d6d4026d9c035b300db638366c403e9bc04d35809a670214c60368fc01d1e80da3b00b4720368dc01d1a80da3300b46201e5bc024b58079670092c601e55403c9f80793d00f25e0124ac06c9500792701d24c01248c04c3580a86301b07c02a0ec0441c80a83301b0640220c51781800a82b01504601e06c02409806c6600d8ac00e97401d2c803a550074a201e574024ac8079550092a202616405428806c6e00d8bc00e9b401d34803a650074c201a5b803cb680796c0092d201a594034b10049610092c001a1a405430c1945f8308ae00e97c01d2d803a570074a600e92c01d2380795f0092b601e55c024a980494b00f28e00e4bc01c9580392700724602a16c0542980a84b46409466011801c1580382300f03601204c03633006c5600b4ba01696402d2a805a5100f2ba01256403caa80495100b25401649804c2c80a85100d8dc01b17802d36805a6900b4ca016984034b700796d00f2d80125a4034b28069620092c201258002c9500592600d0d202a1860b22fc1545700b4be01696c02d2b805a5300b49601691c03caf80495b00f2ae01254c024a580794700b25e0124ac02c9500592700b24c01248c0542d80a8530150968c4128cb82300582b00b04601e06c0240981dd6f03bace02edbc05db580bb670176c602ed6c05dab807a6f0094d601e99c02531804a5b00f4ae01e8fc0251d80ba3a00f46e02e8d80251980896a0112c40225680449d00893200f2540124880443781286e0110d601a1a8044338068660110c60221880442d80885a0110ae04a1580441f80583e01107600e0e80441b8038360110660160c803c1580782a00d8cc01b15801d2e805a590074aa01694403cae80495900f2aa01254406c9500e9260250ba02216404c2a80885100d8dc01b17801d36805a690074ca016984034b700796d00f2d80125a4034b28069620092c201258006c9500e9260250da01a1a4034328088610258be02716c04e2b812c5301169c03e57c04cad8099570172a603e53c05ca580f94701728603e4d403c2f80485b00f0ae01214c03c278078470090860120e403c0f80481b01b03401e05c0740b0048138248bf04515c07d2f80ba5b01f4ae02e94c05d2580fa4700f2be01256c03cab80495300929601e51c03c9780492b71625401e49d448930049230250be02216c0942b8088530110968bc12809423c1004601705e0220ac05c1380882300f03601e05c02409c2456f844ace01b1aa0f23141a45a01f4de0429ac07d33810a630214b603e95c01d26c1724c00b48305090003cb780496b00f2ce01258c024ad80795779829a0124c403c9780492b71425401e49d440930049230150d602a18c0542da2e05a32c0ad04c1060782000a82b01504601e06c02409806d7600dacc0271a406e3080dc590076da016da401db2805b610134fc0129c804d37004a6d7da4d80129a402532804a620094c201298002526804a4573c47c0128c804cbf00497d7d62f80125e8034bb00497500d2e80125c804cb700496d7a42d80125a8024b48049680132cc01259404cb20049620092c201258006ca700494d00b27c00e4e801c9b0049320130d202a1842a814804821796032012044026b4805a6900b4c201e598024b280695e0092b401a558024a900793e00927a0164b801c950039260092440221a403c308118190090220135a4035b4807b610074da0169a401d32805a6100d2dc0125b4034b600496500d2bc012549ce8970049220110d20221842a00c80481100dafc01b5b80363c80dc710076fa016de401dba805b7100d4fc0129f60613e004a790094ea0129c802538804a7000d4dc01298802526804a4573847c0128c8034bf00497d8162f80125e8024bc80497800d2ec0125d4034ba0049720092e20125c0034b700496d7d42d80125a8034b300496500d2c8012588024aabd115401b29c01253402c9f00393a00726c0124c80343c80a8710a4052012085e480c8048110096c4026d6803dab005a3900b4620125a8034b300494d00f27c0124f401c950039260130b402615803c1c80883100dae40275a803635009c6600d8ba00ed3402da4803b4500b68201a9f802539004a6a0134cc01297402526804a4a00949201292003523004a458124880129040851f004a3200d2fc0125f5f20be00497a00d2ec0125d4034ba0049720092d4026598024ae80694e00929a01a530024a500494900929001a518024a2bde144009284012504024a000593e00727400e4d80249900986a0130cc02a1240342080a82900904202a06402408804b4c7c42f801e4f00249800db5a00f6ac0168e402d18bdd16e0092c401256806cab00494d00f27c0124f401c9500392601b0b403615803c1c80883101b6f9014d70025a600494800f28801b5e806e3500dc6600d8bafe4d4401da6805b4900768a016d05f913f004a720094d40369980252e804a4d0094940129240252440724600948b01891002520810a3e009464f8c5f8024bebe117c0092f401a5d8024ba8069740092e40125a806cb300495d80829c01253403ca600494a009292012520034a300494500d288012508024a080494000b27c00e4e801c9b00493201b0d40361980542480a8410150520120840540c80481100b6b4026d5802537004a620134b401e95802d1f004a3200d2dc0125a8034b30049620092b402655803ca700494d00b27c00e4e801c9b00493200f25c0124b404c2d00985600f05202208405c0c80481100b6b4026d5802537003a6a0074cc01298804d2d009a5600f49c01690802d1f003a3a00746c0128c8034b70049620092b402655802c9f00493200925a016498024928059240130b4026158044148088210170320120440363f003c7d0078ea0171c802e35009c660076ec00edd402db5009b660216bc016d4802da7005b4d00d4fc0129c802535009a660094ba01295402d27004a4200947a0128e80251c804a3800b46c0128d60111a004a3100d2fc0125e8034bb0049720092d402659807caf00495d00b29c01253402ca600394a00728c01251401ca200494200b27c0124f402c9e00493a0092720124e002c9b0049358022680124c8024988049300130d40261980541c80583101705201208405c0c804811 17 131071 7 127 11 2047 23 8388607
def cc_33_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c19c7ace0b64e2476a8d344219220ba9d5cc12e00d5e2493b749c02303d0f1271ac37829bc00d70e6b01324699200c6065b1022170c694463a1b1005900280811060011 0x271ac06e3180db6f00f6d601ada804db3806b6600f6c6012d3c025a7004b4d01f4de0269ac04d33816a6301b49e03690c03d1f803a3d01b4760368dc01d1a807a330092de03a5b8024b58049670092c6012588024aa80494300926e0364d80249a80492f00b25c0124ac024938049230092440261ac0643180c84301907601e0cc0641580c82300903602a0640240980481100fade01f5b803eb5807d6700fac60375880262f009b6b01b6c601ed7803da9807b5200f4de01e9ac03535007a6700d4cc01e98c03d22804a3f00947c0128f407cb780996b0132ce03e58c03caf80795b00b2b201e55c03ca980595101b27e0364cc03c9780392d00f25601e49c01c928079230130d604618c03c2d80785900f0a602a14406c1980782b00f04603e06c07c0980dd6f01bace02b1ac0563180ac5b0176de02edac05db380bb630176b602ed5c055a780ab4300f4de0129ac03d33804a630094b601e95c02521807a3f00947601e8dc0251980895a01128401e4a80443781286e0110d601a1a8044338068660110c60221880442d80885a0110ae0361580242180484201107e0160f80441d80383a01106e00e0d80441980583200f03b1295be24ab3c4846b88c8c603716c06db7c4536e00f6d601ada806db3806b6600f6c7110d8803dadc4335a01b6af108d58025a7804b4e00969a03e9bc0b53580fa6702d4c605a96c07d2b80fa4f02d48601e8fc01d1e80da3b00b4720368dc01d1a807a3300b46201e5be200b700496b00f2ce01258e1f8b100495b87c2b401e55e1e8ab00494900928601250403c97b9f12e00925601e49c02491a7d1220230d604618c08c2da3605a33a0ac04610c06c1dc3c03900f0660540c407c1581182300f0361580640240980d01100daec01b59801db6805b690076ca016d8402536804a690094ca01298402526804a3a53246c0265f8034bb00996e8622d802659804cb243015400b27c00e4d8024970098690150c30b806401d36803a6500f2cc01a578034ab00592e00724c0460640362f003a6d00b4d200e99402d3080696e0092da01a5b0024b48049650092c4012584024952971260110d2022184036bf006d6e0076fa016de401dba805b7100d4fc0129f61c93e004a790094ea0129c802538804a7000949a0128e94b11b00697e8702f801a5d8034ba00696e00d2cc0164f801c9b00492e00d0f202a1c61600c80dd7c8648c90c9170034be0049708648dc02717801d36805a690074ca01698404cb700496d00d2d80125a4024b28049620092c2012514024952941260110d202218404e37806c6786c8bf0c51761aa2bc344550294de01a9ac03533810a630294be00e9740852d805a590294ae00e95408529805a5102149605291c024b780496b0092d201259c024b18049610092be012574024ad8049590092ae012554024a980495100929601251c0249780492b00925401249d4989300492300d0d602a18c0542d8088590150a602214405425a3504a33808c02a0ac0541180481b0090260275b806eb6c324560074ba01696401d2a805a510092ba012564024aa804951009254a484980442c80885100d8d40271a40363300dc6100d8ac012564024a880492a52224c0375be18ab7009d6b00dad402759c036b300dd6301bac50c11b80a537809a6b0134ce04298c06d2f803a5d01b4b601696406d2b803a5501b4a6016944024b780496b0092ce01258c024ad8049590092920124bc0249580492a00924ea404980249180986b0150c602a16c0442c80a8530110a202a0ac0541180481b009026022582148360088680130c802218008d3e004a700112e10b41f00343c0068740110e0012580046b7008d6d8528bb0ad15401d2e805a590074aa016944024ac80492a01724c02212804411005a4800748801252214ab7006d6a00dacd0a15880462f003a5d00b4b200e95402d2880495100925402e4980443100884801104401204a172b7c2c5670176de02edac05db380bb630176b602ed5c02537804a6b0094ce01298c0252d804a5700947e0128ec0251d004a3701746c0128cc044b100895a01126401248804437c2a06e0110d601a1a8044338068660110c60221880442d80885a0110af09c1580441f80583e01107600e0e80441b8038360110660160c802411804822874adf0dd59c0a5b7810b6b0296ce042d8c085ad814b570094de0129ac02533804a630094b601295c02526804a3f0094760128e80251ba8b2360094670cc5b8034b342f15600b27c00e4d80249700a86b0150c602a16d1a02d19b05601507602a0cc0241580482384c03201b5d8036b3006c7a0138e40271a804e34009c628368c107516001d36805a690074ca01698401d26c1924c00b48305890003cb680496900f2ca01258406ca680493101b25403a49804c3480a86103b083048100036b7003a3d00b47200e8d402d1880e93e00f27a0124e40349a8069320092620124c006c9500e9260110720220c4036bf006d6e00d8f401b1e00363942347000d8d401b18801d3e805a790074ea0169c401d26c1824c00b483054900034bf00797d00f2f80125e4034ba8069720092e20125c006ca680493101b25403a4980343c80a87103b0830441020e23200db7c8386b001e5b0024b0009c6e8388bc00e97402d2c803a5500b4a203a57803cae80495900f2aa026548024a880495001b25403a4980442c808851 17 131071 7 127 11 2047 23 8388607
def cc_33_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d43a1ab57e709f19074af9b2416c801af066b809aa876a805aa00676659d0166a157eb85de395f31512d523c2428ccf13234eecd1842d2e893431d4f05bb310ac8410307d10003e 0x11adc0235b4055ac80ab510074ba01696401d2a805a510092b202a4f80249900492a01724c02208805637809c6b0138ce02b18c05db7809b6b0136ce02ed8c055a780ab4b01568e02ad0c02537804a6b0094ce01298c0252780aa4e00949601291c02521804a4200947e0128ec0251d004a3701746c0128cc044990049220110df1781b80443580686a0110ce01a1980443180886201109e02a138044258088470110860221080441f80583e01107600e0e80441b8038360110660160c80240e80dc6f0138d602719e33231814b6f0136d6026d9e321b1814b4f01b696036d1e311a1804a6f0094d60129a802533809a660094c601295402527c3e24e00949601291c02521804a4200947e0128ec0251d004a3754446c0128cc024b7c6016e0092d60125a8024b38069660092c6012588024aa80494f8be29c01252c024a38049430092840124fc02c9f00493b0072740124dc01c9b0049330092640261ac0643180c84b0190860320ec0641980482b00904601206e2e80c8048130090220271b804e31009b6e0136c401ed3803da6803a3d00b47200e8d402d1880794d00f28a01e4f403c9a80883901106201f5bc04eb7007d6d00f8ac026dbc035b5806b670136c601ed7c03dadc5b35900f6ae01ed4c03da8809a6f00d4d601a99c04d31807a5f0074ba01e96c02d2c807a570074aa01e94c02d2880fa3f01b4760368dc07d1980496b00d2d401a59c034b300496300f2ae01e55803caa80793f00f27c0124ec03c9b8049337da26401e4bc0249580f92a00f24e01e4980249180686b0130c601e16c0442c80785300f0a20360ec08c1980f82b01f04601e06c02409807c6f00f8dc01f1b404db7806b6b0136d201ad9c04db180db6101b69e036d2c06da480db4701b686036d0404d37806a6b00d4ce02698c06d27803a4d01b49601692406d23803a4501b48601690406d1f80da3b01b46e0368cc03cb780796d0092d601a5a8034b380696600f2ca01252c034a500494900f27e0364f80249d8079370092660364c803c9780492b01b25401e49d5089300492300d0d602618c06c2580884901b08602210406c1d80d83301f05604608c03c0d8048138a88c8036df22c1ae00db4c01b29001e5100373c00db6c01bae00135822a1ac00db5000d6980364e22889a004b5c0138dc0271a404e3100dc618a88bc01316406e29004c510098a001ada8035b300db4901b68200e93401d2280696a00d2cd14c578024ac80d9520092a20364f806c9900d92a54024c01314006f38007a6801b4c11449500251e009e7e00dcf40279e40373c006e76013ce40379c406f38004d6e00d8f401b1d806e3480dc6101b6dc036db406db6007b6a8ae6d201eda003db345636500f6c8036d8806db080db608aa6ab148d50035a7006b4d0074da0169a401d32805a6100747a0168e401d1a805a3100d2f401a5d8024ac80d94e01b28401e4f406c9d0049390092711404d803c9a8079340092620364a94f09300a8690150c20320e406418809d6e01bada026da406db0807b5900f6a200e97402d2c803a5500b4a201e57403caa8088590110a20271ac06e3180db6f89c6dc026dac035b5009b6700d6cc036d8c06db1007b4f00f69c01ed3407d37809a6b0134ce05a98c06d2780da4301b47e00e8f406d1d805a3901b46e00e8d406d19805a3100f2de0125ac03cb380496300f29e01e53403ca280792f00925601e49c0249180986b0230c603610c06c1d80883901b0660220c407c1581182300f03601204c05637809c6b0138ce02b18c05db7809b6b0136ce02ed8c055a780ab4b01568e02ad0c03d37804a6b00f4ce01298c03d2780aa4e00949601e91c0252180aa4200f47e0128ec05d1d007a3701746c0128cc044a100792a0110de04a1b80443580686a0110ce01a1980443180886201109e02a138044258088470110860221080441f80583e01107600e0e80441b8038360110660160c803c0e807d6f8b4adc0275ac036b5007d6700dacc03758e2cab1004c5e01b6de026dac04db3c4f36301b6be01ed6e219ac807b5701b6a7134d4407d37809a6b0134ce05a98c06d2f803a5d00f4b601696403d2b803a5501b4a601694407d1f80da3b01b46e05a8cc03cb780496b0132d401e59c04cb300496300929201e4fe1e89f00493b00f26e0124cdf609900792f009256e344a803c93a9a1260092460261ac08c3180785b05e0b203614e2602880d83b02306603e0ac08c1180781b00902601b5d8036b3009c6901b8c203716404dbf006b7a00d6ec026dc804db700db6d01b6d8026da803db4807b680136cc026d9404db2009b6200f6c201ed80025a7004b4d0074da0169a401d32805a6100747a0168e401d1a805a310132fc0265c804cb700796d00f2d80125a403cb28099620092c2012580024a480494101d25c03648804c3480a86101b07203a0c40740c80d81100dafc01b5b80363c80dc7100d6fc036df406dbe006b7a00d6f201ade0035bb006b7500d6e801adc803db8807b7000d6dc01ada8035b3006b6200969c012d3401d3e805a790074ea0169c401d1e805a3900746a0168c4034bf00797d00f2f80125e4034ba8069720092e20125c0034b70069620092920125040749700d92200d0f202a1c406c1c80e83101d032036044036b9009d6a00d8fc0371f406e3e006c7a00d8ec01b1d40363a006c720138d40271980262e806b6a0136cc01ad7403da7006b4d00f698012d28025a4804b4800968c01ad14025a2006b4200d68201ad0001d26805a4900748a01690401d1e805a3900746a0168c4034bf0069720132d4026598024a880693d00d2740124e40249c00693600f26a01e4d00249881092e01b2440261a804c3300a84901508202a0e40341880a8190150220371f002524007a4000947801b5e806e3f00dc7d01b8f801b1e80363b00dc7500d8e90111c806e3500dc660098ba036da806db3006b5d00d69c01ad34035a6004b4a009692012d20025a3006b4500968801ed0a021a0807b4000749a01692401d22805a4100747a0168e401d1a805a318822fc0365c806cb500d9660092a201e4f406c9d00493900927111c4d803c9a8079340092620424b806c9100d86a01b0cc02a1240542080a83901506202a06405408807d6f00fadc01f5b404e37806c6701b8be03717406e2b80dc5500d6d6036da406db180db6101b6b6012d64025a9804b5101b69603e9bc03535806a6702d4c603697c01d2e80da5b00b4b203695c01d2a80da5300b4a203692c06d2380da3f01b46601e5bc03cb680496b00d2ce01e594024b180495b0092b201e55c024a980495100929601e51c03c9f80493300f25e0124ac03c9380492300d0d604618c06c2d80885901b0a602214406c2580d84a01b08c0360cc07c1581182300f03601204c04eb7806d6700d8d701118c06e2d807b6f01b6dc01edb403dad807b5a00f6ae03ad5803da7bde34e00f69a03e9bc03535806a6701f4c603a96c0752b80fa4f01f48601e8fc01d1e807a3b00b47201e8dc01d1a807a3300b46201e5bc024b58069670092c601256c03cab80794f00928601e4dc03c9b00793500f25e0124ac03c9380492300d0d604618c0742d80e85a01d0ac04610c03c1d80883900f06601e0c407c1580f82300f03601204c04e3580dc6300f6de036db803db5806b6a00f6ce01ad9803db1807b6200f6aa01ed3c06da7007b4d01f4de0269ac04d3380fa6301b49e03690c03d1f803a3d00f4760168e403d1b803a3500f4660168c403cb780496b00f2ce01258c024a180793700f26c01e4d403c9780492b00f24e01248c04c3581186301b08601e0ec0441c80783300f06203e0ac07c1180781b0090260375bc06eb7009d6b00dad402759c036b300dd6301dac401f17804db580db630096b6012d6406da480fa6f0134d602699c0b53180da5f0074ba03696c02d2c80da570074aa03694c02d2880da3f01b46601e5bc024b58079670092c601e5140249980792f00925601e49c0249180986b0230c603616c0442c80d8530110a267811006c1980f82b02304601e06c02409806b7400d4780128d0026b7804d6e009ada0271bc03633807c5f00f8ba01f15c0762a806b6b8826c601ed6c03dad007b5600f6a6036d2c03d37807a6d00d4d601a9a803533806a6600f4ca01e98c0352d806a5a00f4ae01a95803d29807a4b00f48e0128fc0251f004a3d01f2de01a5ac034b380f96300f2be01e56c02cac80795700f2a6016544074a580e94701f27e03e4cc03c9780392d00f25601e49c01c9280792300d0d604618c03c2d80a85900f0a601e1440742580e84a01d08c0460cc03c1580782301f03603e04c04eb7806d6700d8d603718c06e2d80db6f00d6d601ada8035b3806b6600f6c601ed6c06dab804b4f00969c012d3407d37806a6b00d4ce05a98c06d2d80da5701b49e03690c03d1f803a3d01b4760368dc01d1a807a330092de01e5b8024b680495b0092b401255c06cab00494f0092860124dc06c9b00493500925e0164b8024958049270092460124880343580c8630190b603616806c2b00c84301907601e0cc0641580c82300903602a06402409804811 18 262143 7 127 11 2047 23 8388607
def cc_33_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xfbdb7d21be803eb12e5a0712374c7ba306ca8e6089abf8b38ce8c9fc64022815110677233924d8a7e9e4e4e41a7201340a998140591f618c56c5f86209e8e048317e0031 0x6d7a00daec0271a804e33006c5e00d8ba00ed3402da4803b4500b6820129f40253d006a760094ea03697802529004a4d0094940129240252448024600948b1fc91002520804a3a55846c01a5f8024be80496a0132cc036578024aec7015c0092aa01254a020a700494d00f298012514024a10049410092800164f801c9d0039360092640124b80249680986a0130cc0321240642080a81900902201e930025202e314c00929004251001ca00109240094d401299803d2747c24200747400e8d8034b700496d0092b402655802c9f00493200f25c0124b404c2d00985601703201204401e3e805c7a00d8ec00f1d40a62f005c520076fc00edf402db5009b668fa6bc016d4802da7005b4d0094fa0129e80353b004a7502d4bc01294801d25003a4600947a0128e80251c804a3800b46c0128d63d91a004a3100d2fc0125f4024b50099668de2bc01254802ca700494d00b29800e52801ca300494500728801250802c9f00493d00b27800e4e801c9c80393800726c0124d401c9a0049320092620124c00249700492d0130d40261980641c80583101703201204403535006a6600f49c03690801d1d00796e0092da0164f80249900792e00925a02e06402408805c7a00d8ec00f19406e2f005c520136fc016de8035bb005b720076ca036d7802da9004a7d0094f401a9d80253a80da5e0094a401293401d25003a4600948aaa49100251e804a3a0094720128e002d1b004a358f24680128c404cbf00497d01b2bc01254802ca700494d00b29800e52801ca300494500728801250802c9f00493d00b2780124e80249c80493800b26c0124d40bc9a0049320092620124c00249700492d0190720160c405c0c8048110094d001e99003cb600496800b2c801258002dad00db5600d4d401a99801d27003a420074740128e401d1b004a3100f2dc0125b4024ad00d95601b29c01250802c9f00393a00726c0124c803c9700492d01b0b40361580641c8058310150320120440a5b7005b6200b6b4036d5803d37005a6a00b4cc01698806d2d00da5600749c00e90801d1d004a3900746c0128c4024b500696601b29c01250801c9d00493900927000e4d80249880492d0092540124a402c9300492500b24801248406c2d00d8560190720160c4044148088210298fc0171c802e3500dc660078ba00f1563b9bf005b7a00d6ec016dc802db500db660076bc00ed740253e804a7a00d4ec0129d406d2f004a5200749401292402524003a460094820128f40251d004a390094700168d80251ac7623400946203e5f8024be80496a01b2cc036578024a900594e00729401252401ca4003946009284012504024a000593e00927a0164f00249d0049390092700164d80249ac751340092640124c40249800492e00925a0361a806c3300c84900b0820320e402c1880a8190090220135bc026b7004d6d00d8de01b19c03e2f807c5d00f8ae027154035b7806b6b00d6ce01ad8c03daf807b5b7bc6b201ed5c03da9807b51013696026d1c03537806a6b00d4ce01a98c03d2f803a5d00f4b601696403d2b803a5500f4a601694404d25809a4701f47e0368ec06d1b80fa330092d60125a8024b480496700d2cc01258c024b080495700d2ac012554024a580494700927e01e4f80249d8049370092660124c80249780492b00925401249c03c9300492300d0d601a18c03c2d80885900f0a601e14404c2580984a01308c0320ec0641980c82b01904601206c02409809d6f00fadc0271b80262f009b6f00d6d601ad9c04db180db5f01b6b6036d6406dab80db5301b6a2036d1404d37806a6b00d4ce02698c06d2f803a5d01b4b601696406d2b803a5501b4a601694406d1f80da3b01b46e0368cc024b780496b0092d401259c034b300495b0092b20125240249f80d93e0092760124dc0249980493200925e0124ac0249500492755024c01248c034358098630190b6022164064298088510190760320cc0641580c82300903601204c06e36809b5a0136ac012d280249d0049398e226c0124c404c2d009856007698016d0171926005a4801b48801690004eb7806d6701b8dc01b1ac06e31c7046201b8b603716806e2b00db6f01b6dc01adac06db1807b6201b6b6036d6806dab80db5600969e012d38025a6814a6f00d4d601a99e3793180da5b01b4ae03693c06d2180da3f00747a0368ec02d1c80da3700746a0368cc02d1880496f0092d601259c024b180495b0092ae01253c024a48049430092820124fc0249d8049390092660124c40249780492b00924e01248c0343580c8630190b603616806c2b00c8430190760220e40641980883101905603208c0240d804813013ac4023178055ac80ab510074ba01696401d2a805a510092a202a4f80249900492a01724c0221880242d00884801107402208802409009d6f00dace02b1bc03635806c670158c602b16c0562b80bb6f00d6d601ad9c05db180bb5b0176ae02ad3c055a580ab470156860129bc02535804a670094b601295c0252780aa4e00949601291c02521804a4200947e0128ec0251d004a3701746c0128cc044b100895a0112940224c80249100886300f0c402216c0442d0088578da0ac02213c0542700884b01108e02210c0442100883f00b07c0220ec01c1d00883700706c0220cc02c1900482300904401207404eb7806d6701b8de01b1ac03633c7e46301b8b603715c0a5b7806b6b00d6cf1e8d8e3c1ad814b5702969e036d2c06da3c743430094de0129b402535804a6a0094ce01a99802532804a5b0094ae01293e1f927004a4b00948e01290c02521004a3f0094760128e80251baa72360094660125be398b700496d0092b6012568024abc7215600929f1b8538024a58049470092860125080249f80593e00927600e4e80249b8039360092660124c80249780492e00925a01a1ac0643180c85b46e0b467c1580642580c8430190760320cc024158048230090371b00640240980481100969803a4f00249800db7c8d26b8012d30024a400e94400969801b5e8036bb006c5e00d8ba00ed3402da4803b4500b6820129e80353b004a6501b4bc01294802526804a4a00949201292235123004a4501d4880129040251d2a52360132fc0125e8034bb0049720092ca036578024a946814e00929a03a530024a500494900929119c518024a280e944009284012504024a000593e00727400e4d80249900c84901908202a06402408807a4c00948003a530024a400e94400928000f1f402e3d006c760078ea05317802e29003b7e0076fb194d7802da9005b4e00b69a0129e80353b004a6502d4bc01294801d25003a4600947a0128e80251c804a3800b46c0128d40751a004a310132fc0125e8034bb0049720092ca06e578024a900594e00729400e518024a100593e00927a0164f00249d0049390092700164d80249a80e9340092640124c40249800c83900b06202e06402408804a6800f4c803a5b0024b400e9640092c00531f802e39003c5d0078ab18cdf802dbd006b7600b6e400ed7801dae804a7a0134ec01299406d2f004a5200749401292402524003a460094820128f40251d004a390094700168d80251a80ea3400946206e5f8024bd0069760092e401259406caf00495200b29c00e528024a480394800728c012508024a080494000b27c0124f402c9e00493a0092720124e002c9b00493501d2680124c8024988049300190920161040641c80583101503201204404e37009c620096dc012d8806da700eb4d00747a0168e401d1a805a3100929a0125140249e80493900926a0124c40441c808831009ade0135b8026b6809b6f00d6d601ad9c04db180db5f01d6b7184d6406dab80eb5301d6a20269bc03535806a670134c603a97c01d2e80ea5b00b4b203a95c01d2a80ea5300b4a20528fc06d1d80da370374660125ac024b50049690092ce01a598024b18049610092ae01a558024aa80493f01d27c0124ec0249b8049330092640124bc0249580492a00924e03a4980249180686b0130c603216c0442c80c8530110a20320ec0641980c82b01904601206c02409809c6b01b8c6036dbc06db7009b6b00d6d4026d9c035b300db6301d6c4012d3c025a7004b4d0294de0269ac04d3381ba6301b49e03690c06d1f803a3d01b4760168e406d1b803a3501b4660168c4024b780496b0092ce01258c024a48049430092820124bc024958049270092460261ac0643180c8430190760220e40641980883101905603208c0240d804813 17 131071 7 127 11 2047 23 8388607
def cc_33_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xf44379c0fce01e700f10578013bd07d78eda636ce0b414da080ce04e7003232b75b8b8455bc0ebe413fbf8c6742e69f83edb425ba4266ece7984eca189d82d3012080012 0x1b5b804e2ac9f35500f2aa02612804c23004b4000927001e4d1f0236809b5a0136ac01ed2803c9ec9c13a93626c01e4d404c2d0098569228c803ad700249c00693400f8d124d162489ac009d6e013ac401b19a48a2f007b5901b69200e97402d2c803a5500b4a201e57403caa8088590110a20275bc036b3c9e46e00d8d727518e4d23100dc5b9248b5235159ef9b7804b6e00d6d6012d8c025b149935b9206b5260d5e4b9ab007b4f00f69c01ed3407d37806a6b00d4ce05a98c0b52d80fa5701f49e05a90c07d1f803a3d02d4760168e407d1b803a3502d4660168c403cb780496b00d2ce01258c024ad80795700f29e01e53403ca280494300d27e01a4f403c9b80693500926601e4bc0249580792700924601a1ac08c3181185b4720b468415808c2181183b0110720460cc0441880f82b02304601e06c02409c0557c00f26801b9f402738807d7d7bcaf80135b8026b680dc7d00f8ba0371564a9b1007b5200f6a0036d2801d3e805a7100f4ba03e96407d2a807a5100d2fa01a5f0024b880497000d2d40125a4034b300496100d2ac01a55403c9e80793c01b25401e4980643880a85900f0a203612806c23009d6e0138dc02718a499aa807b4d00f29a03652806ca3007945013adc012db8035b5006b660096c5244d5406da700eb4d00747a0168e401d1a805a3100d27a0364e80249c80993600d26a01a4d0024988088390110620139f80273e809d7e00d8f401b1d80763500dc699248d003719806e30809b7e00d6f401add804db9007b6e01b6da01edb0075b500db699206d0036d9806db280db6400f6c4036d8403db0003a6d00b4d200e99402d30803a3d00b47200e8d402d1880697a0092f201a5d8024b880696600d2ca03653806ca100793d01b2740124e40249c00d93600f26a01e4d00249880d92a01d24c02a1a40543080c83901906201318801d26805a4900748a016904024b480496100d29a02212404420809d6201d6ba01e5740273f004e7d00daf40275c8076b548e56800fac401f580035bd00eb6a91a6d000e9b402d34803a6500b4c200e97402d2880697a0092f201a5d8024b880696600d2ca01e57403cae0049510092a00364a80749300a8690150c203214404eb7806d670158de01b1ac0363380ac630158b602b15c05db7806b6b00d6ce02ed8c05dad80bb5701569e02ad2c055a380ab430094d601a99c02531804a5b00f4ae01e93c05527004a4b00f48e01290c05521007a3f00947602e8e803d1b80ba36009466022588044ad00894201127401e4a8024318048620110b60221680442b81285601109e02a138044258088470110860221080441f80583e01107600e0e80441b8038360110660160c80341580682a00f03a0135bc026b7004d6d0138de01b19c03e2fc5a45d01d8af29d156531b7806b6b00d6cf28cd8c03dafca035b92c6b3250d5c03da9c4435191e697230d1c07d37806a6b00d4ce05a98c03d2f803a5d01f4b601696407d2b803a5500f4a60169440b52580fa4701f47e05a8ec07d1b816a330092d601a5a8024b480696700d2cc01258c024b080695700d2ac01a554024a580794700f27f1004f80249d807937009266fb84c803c9780492b71c25401e49d5709300492300d0d604618c08c2dc8b05900f0a60c414408c25a3804a34008c0460ec08c1980f82b02304601e06c02409805b5a0136ac01a9b803531009a5a00f4ac0128e4025188069660092ca01256804cab00d94e0092840164f801c9d00393600926401e4b80249680985a0130ac0320e402c1880a819009022016d6804dab005a6e00b4d401a99802d31009a5a0134ac00e93801d21003a3a00746c01a5b8024b100495a0132ac0124e40249880492d0092540124a402c9300492500b24801248404c2d0098560190720160c40441480882100d8fc0171c802e35009c660078ba00f154035bf005b7a00d6ec016dc802db5009b660076bc00ed740353f004a7d0094ea0129c802535009a660094920129040251e804a3a0094720128e002d1b004a359124680128c4034bb0049750092d402659806caf00495200b29c01253402ca600394a00728c01251401ca200494200b27c0124f402c9e00493a0092720124e002c9b0049359102680124c80249880493000925c0124b404c350098660190920161040641c805831015032012044036b7806d6700d8d601b1a803633006c630138b601adac035b5006b6700d6cc01ad8c04dad809b5a0136ae026d58025a7804b4e00969a01a9bc03535806a6700d4c602696c04d2b80da4f01b4860368fc01d1e80da3b00b4720368dc01d1a80da3300b4620125bc034b700496b0092ce01258c024b100495b0092b401255c04cab00494f00929201250c024a080493f0092760124e40249980493100925e0124ac0249380492300d0d601a18c04c2d80985a0130ac03210c0641d8088390190660220c40641580c82300903601204c036b7806d6700d8de01b1ac03633806c630138b602715c035b7806b6b00d6ce01ad8c04dad809b5701569e02ad2c055a380ab430094de01299c02531804a5b0094ae01293c02525804a470094860128fc0251d804a3700946601a5a8044ad0089420112640124880343580686a0110b60221680442b80985601109e02a138044258088470110860221080441f80583e01107600e0e80441b8038360110660160c80241180482200903a01b5bc036b3806c6f00d8d601b19c03631809c5b0138ae01adbc035b5806b6700d6c6026d6c04dab814b4f01b696036d1e439a1804a6f00d4dc0129b402533804a650094c60129880252d804a5a0094ae02695802527804a4b00948e01290c0251f804a3b00946e0128cc024b38069660092ca01256c024ad0049570132ac01253e430a700494b00928e01250c024a100493f00b27c0124ec01c9d00493700726c0124cc0249900492f00925c0124b4034358068630130b602616804c2b00c84b0190860320ec0641980482b00904601206e4280c80481300902201b5bc036b3806c6b00d8d401b19803631809c5b0096d6012da8035b3804b6600d6c6026d6c04dad009b570136ac01ad3c035a7006b4d00d4de01a9ac03533806a630134b602695c07d27816a4902d48605a90407d1f803a3d02d4760168e407d1b803a3502d4660168c4034b780696e0092d601a59c024b18069620092b602656803cab80995600f29e01e53403ca280494300f27e01e4f403c9b80793500926601e4bc0249580792700924601a1ac0343180985b0130b402615808c2181183b0110720460cc0441880f82b02304601e06c02409806d6f00dace01b1bc03635806c6700d8c602716c04e2b806b6f00d6d601ad9c035b1809b5b0136ae02ad3c055a580ab4701568601a9bc02535804a630094b601e95c03d27804a4b00f48e01290c03d1f804a3b00f46e0128cc034b500895a0112840224c803c9500486b0090d402216c0442d0088570130ac02213c0542700884b01108e02210c0442100883f00b07c0220ec01c1d00883700706c0220cc02c1900782b00f05401a074026b7804d6e009ada01b1bc04e36806c6700d8ca01b17c0362b806b6f00d6d601ada4035b3806b639066c201ad7c035ad806b5700d6a6026d2c04da3806a6f0074da01a9ac02d34806a670074ca01a98c02d30806a5f00d4b601a95c03529809a4b01348e03e8fc0b51d80fa3702d46601a5bc034b747316d00d2be01a578024ad8049590092a601a548024a880494b01329401e51c04ca300793f00927601e4dc0249980792f00925601e49c0249180686b00d0d201a18e4103080685b00d0a602612c04c250098460230760460cc07c1581182300f03601204c025a647115c00f2780124c0025b5004b6600d69c012d0801d1e803a3500d2dc0125b4024ad00995601b29c01250803c9f00493d00725400e49804c2d009856 17 131071 7 127 11 2047 23 8388607
def cc_33_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f4044e5a2309108287c140a6a050101827c09be001f000f683740eb9c09b238d900650f2d8a1670ab3805745254ccdf9650be1ed30ec14710a1d370e0106c08006c0000 0x6c620138b401ad6804dab006b4d00b4b402695801d1e805a3900746a0168c401c9ecbe13900f26a01a4c406c9480985a0130ac02a0e40341880a82900b04201696001d2a4b424434a0880168f00541800393800b26001b1aa5b9ad4bc35600d69a01696a5992b003a3d00b4740168e402d1c4bb23600746a00e8d002d18ac614100727b2e84e403c9aabe13101b25206a168d202b00a83901506202a0a402c10805a380074692e15b804e3500db6e00d6d401ad9a5b9b1003a3d00b47200e8d4074a080393d01b27201e4d40749880d92901507202a0c40541480582196a4b800e9525a122003c5f0078b600f15c01e29803b4e0134b72cc94c01d2580795f0132b601e55c074a980394f00729600e52401ca380394301d28200e4bc01c9180985b0170a600e12c01c2480384301508202e08c03c0d80b81300b47000e8d002dad009b5600d4dc01e9b403532806a620134b401e95803d1c805a3100d2cc01a594034ad00995696229c01a50802c9f00393a00726c0164c803c9700692d0130b402615807c1c80583101503201a04402dad00eb5600f4da01a9a803533007a6500749cb1490801d1d007a3900746c0168c403cb700796d01d2b403a55a578a72be14200b27c00e4e801c9b00593200d25c01a4b40742d00e85601f0720160c40540c80a8119848bf2fd15e5e9adcb935396c69600e97c02d2d803a5700b4a601692c02d25003a4796448c00e8fc02d1980795f9602b601e55e570a980e94b00f28e00e4fd5e89980392b72225200e49c02c918059210170b602e14c05c25a3b04a34608c02e0cc01c158ff02900b04601608403c0d80b8130112d00621b0044340098640110c12ad1c001dbe005b700234f80329c0034bc01887c00d0f001a1d0044384ac56f954ace02b1ac0563180ac5b0076de016dac01db3805b6300b6b600ed5c01da780ca6f0194d603299c0653180ca5b0194ae02a93c05521805a3f00747600e8dc02d1980896a0112b402250802c9900886f0310dc0221ac0343500886700d0cc02218c0443100885b0110b402215c0c42b0038430070840220bc0241700882b00f05402209c03c130088230090440160768eab7d13567a248d743d18e8622d803b6fa106dc016dac01db3805b6300b6c4016d6c02dad003b57a006ac00ed3c01da6803b4500b4df3989b802d35805a6a00b4ce01a99802d31805a6200b4b601696802d2bcce25600749e00e93801d2681696f90e2d605a59e3a0b1c6215b02d2ae05a53dfa0a180593f007276e404e401c9b80593300b2620164bc02c9680592b00b2540124a66489400592700b24d30c4965689200592300924202e1ac05c3180b85b4740b468815805c2180383b1fc0720160cc02c1880582b95205201608c02c1080b81b0170260135ac026b4807c6e0138bc036dbc075b5c9036901b6ce03ad8c075b0809b5f00d6b601ad5c04da980ea6f0074da03a9ac02d3480ea670074ca03a98c02d30809a5f00d4b601a95c04d2980fa3f01b4760368dc0b51980696700d2ca01256c034ad00695700d2ac01254c03ca280793f01d27c0124ec03c9b8049337e626401e4bc0249581b92a00f24e03a4980249180e86b0110d203a18c0443080685b0130a60360ec08c1980f82b02304601e06c02409804e7e009cfa01b5f803eb7007d6c009acc01359004e3e806c750138da02719404e2a806b7a9446d5278da001d36805a690074ca01698402d2c803a5500d2f40125e4034bb00497100d2cc01a594024ac80495800f2aa01e55006c952b51260150d202a1840642c80984a01308c01b1d24e234004b680096c001e4d00363a49b4680094d001e9800251e004e7e009cfa0275b404eb2806c7a00d8ec01b1d250a3549d4699348d125519a02230804b6a0096d2012da0025b3007b628086c201ed8004dad009b5600d69c01ad3401d36805a690074ca01698401d1e805a3900746a0168c4034bd00497900d2ec0125c4034b300696588229cfc850803c9eca513a0092720124e25209b00793500f2680124c5c78952b31260150d202a18404c2d0098560190720320c403eb600795400f6c001e4d00273f004e7d00fada03b5965123f4a147200f8dc01f1b003e31007c6100f8c003b1680762b004b7e00d6f4012dc8075ad00eb5600f69c01ed3403d3680fa6901f4ca01e98401d1e805a3900746a0168c4034bd00497900d2ec0125c4034b300696500f29c01e53403ca60079457e228401a4f80349e80693c00d26afc44c80249880493001f25401e49808c3480786101d0b403a1580641c80c831 17 131071 7 127 11 2047 23 8388607
def cc_33_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xce01ce00cc04c985c803c800c585ba17ba00ba00b093b001ac08ac00ac00a8088eb3870f7e1275916d905ca25c0157895701510c429d17d60d940c820b030016 0x5c5400b8a801e510064244d904400b6a8012d3002c9c011838025068017150064a401194400b6a8022d3002c9c4d903802506801b59804e374df46d00b8aa017152681accde34a9ba69201692802d2480794d9b8294012524024a44db14600f28a01e510024a0cda04a0110920221226c02300884100d8dc0171a402e31005c6100b8c001b1780362c806c529ac8a201adb8035b4806b629aa6c201a9b802d34805a6200b4c201a5b8034b1005c500136d800eda004db2009b609a66a80168e001d1a1a80549a2add34158804e35006b6a00d6cc0168e802d1c80da369c8adf3895b804eb5806d6a013ace01b59a702b1cd75629a88cc01717804db5cd23630076b600ed66679a4803a6f00b4d600e99c02d31805a4900747e05a5bc04cb580996701b2c605a57c03cae80d95b0092b205a55c03caa80d9530092a20364fc06c9980592f00725600e49c02c9180986b0170c602e16c0442c80b8530110a269c11005c1980382b00b04602e06c05c09806c6600d8ac026d6406da880db490074ba01696401d2a805a510092ba012564024aa8049510130b202a14403637006c5e00d6d2036d8401d36805a690074ca016984034b700496d02d2d80125a4024b28049620092c20125800343480a86100d8c4027168035ad009b5600d69a00e8f402d1c803a3500b4620124f40249c80493500726202616804c2b00a83900d06201b1a806dad00db5600d69a00e8f402d1c803a3500b4620124f40249c80493500726203616806c2b00a83901506333517e6622bccb35b9946a6036d2c01d2f805a5b0074ae01694c02d25803a4700747e0168cc024af80495b0092ae01254c024a580494700927e00e4cc0249780392b00724e02e16c05c2980b84b47809469811805c1980382b00b04601206c0240980592400749932092003d22006a4000d29801252003ca200494001b27001649002da4003b440074a000e93263124007a445ee48001e530024a40079440092800364e003d37007a6d01d4b403a959719272f724200b47c00e8e801d1b005a3200f2da01a5a8034b300796500f29cfd850801c9d00393600b25a01a4a80249480592600b24a0164900249080e85a01d0ac0220a40441080ed6f01dacf31d1ae62a3180dc5b0076de016dac01db3805b6300b6b6016d6801dab80eb5600769e016d0c03d37807a6e00f4d601a9a803d33806a6600f4c731098803d2d80ea5a00f4ae01e95801d27803a4e00f48600e90801d1d803a3a00947200e8dc01d1b005a3300b46201e5bc03cb700496b9122d401e59c03cb30049638ec2c401256c074ad00795700f2ac01e53c03ca70049437ea2840164fc02c9f00393b0072740124e5c889c00393700726c0124cc02c9900493100b25e0164b802c9680b86b0170c602e16c0742d00e85601708600e0ec07c1c80583300b06201e0ac03c1480782301104201e06c03c0c80481301702201b1980362b009b5996e6a32e0d2401d2e805a590074aa01694403cae80995900f2aa03a544074a480d92900b2420261640542881b82900b0420168e001d1a006c5e03705201608403637006c5e00d6d3304d8401d36805a690074ca016984034b700796d00f2d801a5a4034b280696201d2c330058006c9480592100d0d202a1840dc14805821 16 65535 7 127 11 2047 23 8388607
def cc_33_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb037602c455801af03580eb005600a70b4c06940c913891308160c0c1807816f001d41ba807500d825a41b284208a40006c28d800c1e16040058000 0xb8a801b5ba7f2b6806c6e9f48bc01ada67e9b0805a6900b4c201a5b8034b1005c5400b8d93ed5f27d23a4e346400bcf13e11b271a2e01697c9ee2e00135b003cb6005d699c68dc02717804db4817b610074da0169a401d32805a619ea2dc01e5b403cb600496900f2cb3d0588024b08049600110d2022184085b3006b6500d6b4026d58035a6805a3900b46202616804c2b006c780078d0016da002d1c003a3435e0893b51a802db54ea35a9e06ac01ad3402d1d005a399de46c0168c40d42d1ae0569da8e000f18002db84eb57c9a2ad800f1a0035bc4ea3700136d8026da004db2003b6002d4d801298003cb2004a6802d4c805a5f003cb6005d6f00badc0175b404e37cff46d00d8cf3f11967ca2fce245d9ec8af3cd154035b5cf23699e26c73b8d86761ad803b590076a600ed46749a5803a6f00b4d60169a401d33805a6300b4c200e97c01d2e805a5b0074ae00e95402d25803a4700747e0168cc0b4b780696b00d2cf1dc58c0b4af80795d9d02b60125640b4ab8079559ce2a6012546318a581694702d27efdc4cc02c9780392b00724e01648c0343580b8630170b602216405c298088510170968f4128d682300b83300705601608c05c0d80b813013af137d5c0036b24e54643580880275ba6fab6806c669c68ac00ed6401da8cd13490074ba00e95403cae80495900f2aa0125440442c80885135408937d9f004f3a4d657400d8d8017152709a4005a4801b29005a510d482a00b848 15 32767 7 127 11 2047 23 8388607
def cc_33_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x969343eee14170a0084813f265f802fb817988bc019c830c2c3519fa7235330c7a3f3b831c828b55e5211284193e08617c308018400945c49022401118107c20086c0008 0xa90adf51959c03635542462a7c8b400e9bc01d35803a670074c600e96c01d2b803a4d00746203e5bc06cb580f96701b2c603656c06cabd3d14da742980125069b8a000392f00725600e49c01c9180a86b0150c602a16d1f82d1b3056a5c08347c10001c1580382301503602a04c036bb006d660138d34351868722c809b7e00b6e4026db801db6803b6c00b6d200ed9402db1005b6100b6c000ed3401da2809a7e00b4fb3fc9f002d3d006a7600b4ea01a9d002d39009a6e00b4db3889b002d35005a6900b4d002699802d32809a6400b4c401698402d30003a4e00749a03e5b4024b48099650092c20364e402c9880592d00b2540124a66689400592601d24b308490024908098690150c240c0e402c18cac02900b042016d2001da24fd27c00d4e935499001d26005a4800748801690006c944c112401b28146c100036b7006b6e00b6c400ed3402da551a34600768a0169b402d35006a6600b4ca01695401d26805a4a00d48c00e91401d2200d93900b2620164a802c9310203900b0632ac0a402c10804d6c00f2d80175a401db4803b610074da00e9968c0b700796d00f2d80125a403cb2d171620092c2012580044348088612020520160840352f005a520092520124840641480582100d6dc016d8801da6803b4500d4dc0169a803533005a6200749c00e9340249c80493100925a0124a80249480492800b24c0124968a8920049210190720160c40641480582100dafc01b5b80363f006c7900d8e54711c68ca38006b7e0076fa00edf002dbc803b7500b6e4016dc402db8006b6e00b6c400ed3401da2806a7e00b4fb4589f002d3d005a7900b4f001a9d802d3a806a7400b4e40169c402d38006a6e00b4db3f09b002d35006a6600b4ca01a99002d31005a559a84a800e93801d2680697e01f2fa05a5f0024bc80697500d2e40125c68a0b800d93900b2620164b402c9500492999825001649807492cbf12400924201a1e40543890003900b0632a80a402c10806d72013ad401b1a804e33006c5d00d6fc016dc802db5009b660076ba00ed3402da5005b4900b69001ad1801da2803b4400b68201a9f802d3ecf227c00b4f401a9d802d3a806a7400b4e40169a804d33003a5d00749c00e93401d26005a4a00b49201692003523003a4500748801690802d20805a4000d29a01252407ca280494101b2720164c402c9680592a00925332c4a002c934c712597a24801248404c3500986601509201a1040541c80583101505201608402db4003b64a046a93c09f00353a017a6c00b4d002699002d304d325401b2512f0490d902a005b4c9de4f800e8f001d184bb12401508001b5ea86a3551146600d8bb428df802db9005b6aa026cc00ed7401da6805b4a00b692016d22881a3003b45007688016d067893f005a7d9dc4f80169e80353b005a7500d4e80169c802d354d22660074ba00e93801d26803a4c00b49401692402d24006a4600748a00e91002d21005a4100b480fe454407ca680494901f28a01250406c9c80593100b25a0164a802494cca12800b24d3144965c8920049210350d46c41980542480a8410150720160c4054148058219d64f801a9d268936009a6401b2512e049002da4003b449d44f801a9d001d26005a4800748801690006c944b7124a1ccfc0275e806e3f006c7a00d8ed4351ca849bf005b720076ba00ed3402da5005b4900b690036d1801da2803b449d24fc0169e80353b005a7200b4cb33c99001d2e803a4e00749a00e93006ca880d94d009292036514024a080d93900b2620164b402c9500492901b25001649806c92cb612400924202a1240542080a83900b06202a0a402c10805d690078dc0271780bdb7017b6200b4ca0169680352b005a4500747c00e8f4024b480496100b2540164980443480886100d4e80168e001d1a003b6c01b6c800f5bc02eb7003d6d0138de01b19c01e2f803c5d0078af42d154035b5d0a3630076b600ed4e849a5805a6f00b4d60169a802d33806a6600b4c600e95c01d2b005a5500b49601691c01d1f803a3e00747a03e5bc034b58069670292c600e57c01cad8049590072ae00e54c01ca881494b01f28e03e4fc0a49980592f00b2560164a802c9380592600b24601a1ac05c3180385b0150b200e14c01c2880b84b47c0946c011805c1980582b00b04602e06c05c09803c6e0078da026da6821b0d0734aa0c68c0169b402d35006a6600b4ca01693402d25009a4600b48a02691001d1f003a3d00929201250402c9500592601109202210404d2a4b512400d4c92d04928233850336c0076c9408d500353a005a380074692cc49001eb7803d6e007ad600f59c01eb1d055620078bc026dae809b1803b5b00b4de0169ac02d35005a6700d4cc01698c01d2f803a5e00b4ba00e8fc01d1f003a3d01f2de0265ac04cb380d9630072be00e56c01cac8039570072a601254406c9f80d93300b25e0164b402c9580592a00b24e01649807492cb212400b2460261ac05c3180385b0070b200e14c0542880b83300b05601608c05c0d80b81300bad53e11980362b009b599d46a33acd2402d2c805a51 17 131071 7 127 11 2047 23 8388607
def cc_33_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xd35b67feb6652d0983724322883e5b798cf301d643a816f18de01ba0b3114ede8f391e01f523e02694cae915c02a84540478c0f001d82390842c0021 0x15055b806db780db6e0136d601ada804db3806b6601b6c74fcd8801d37803a6b0074ce00e98c01d2a803a3f00747a0365bc04cb580996701b2c60364fc03c9e80d93b0092720364dc03c9a80d93300926200e4bc01c958039270072460261ac0543180d83e0150760220e40541980d8320110629000c001c1580382301503602a04c06eb780dd6700f8de0371b803e35806c6a00f8ce01b19803e31807c6200f8b601f16803e2b80dc560074de00e9ac01d33803a630074b600e95c01d27803a4d00749600e92401d23803a4500748600e90403cb780796e0092d60365a803cb38079660092c6036588024ad80d95a00f2ae01e55801c9780392e00725600e4a801c9380392600724600e4880543580a8630150b603616806c2b00784b01109201e10c03c2080382b00704601e06c03c0c80481301502201b1980362b00db5d00f6b2026d5403da880395d0072b200e55401ca88098590150a201b1b80362f006b6e01b6da036db0035b4806b6500d6c401ed8403db000396d0072d200e59401cb08068690150c34f117e9da2b80db5f00f6b6036d5c03da9807b4b01b68e00e57c01cad8039570072a600e52c01ca380393f00727600e4dc01c9980a85b0150a602a12d218251b504601507601e0cc01c0d80381300d8cc01b15801d2e803a590074aa00e944024ae8049590092aa01254404c2c80a85100d8dc01b17801d36803a690074ca00e984034b700496d01f2d80125a4024b28049620092c20125800343480a861a728bf4e115c01d2f803a5b0074ae00e94c01d25803a470092be01256c024ab80495300929601251c01c9780392b00724e00e48c0542d80a853015096908128da02300382b00704601206c024098089680112c14c41b0044340098640110c003e9f0065380069780112e14d41f00343c0068740110e00221a0046b7008d6da628bb4cd15401d2a80795d0092b201e554024a880686a01109400e08801d2253156e00dad401b59a982b1008c5e0074ba01e574024ac8079550092a20221a80443100884800705400e0880440d008812a6cadf4d159c01db7803b6b0076ce00ed8c01dad803b570194de0329ac0653380ca630194b603295c01d1f803a3b00746e00e8cc044b50089620112b400e4e801c9900892a0112440221be9903700886b00d0d402219c034330088630110c402216c0442d008857a5e0ac00e0ec01c1d00882f00905c0220ac03c1500882700f04c02208c02411006c6600d8ac00e97401d2c803a550074a2036574024ac8099550092a349c1740442c8098550110a201b1b80362f003a6d0074d200e99401d3080696e01b2da03e5b0024b480696500d2c4012584064b052c06d00d0d201a19404430d23044011adc0235b693a2ed2a4550074ba00e954064ae8049590192aa0125440343500886900d0cc0221840342b00685501109549411801c11006d6e00dada0271b403632803a6d0074ca0325b4024b48069650092c201a1b80443680685e00d0b201a1480442880884a01308c01692001d22523354a4eadc01b5a8036b35265620118bc00e97401d2a80c95d0092b2032554024a8d2506e0110d40261980443100884901109000e0a801c1300382201903c0220680640b008812a466a80164e001c9a52245f0138b602715e90a29808b4e0072be00e56c01cab80395300729e00e51c01ca180d85f0130b602615c0642980d84f01909603611c0642180381f00703600e05c01c09d2d45fa568ae00e97c01d2d803a570074a600e92c01d2380f95f0192b603e55c064a980c94b01b28e00e4bc01c958039270072474a417c0442dd280570110a602212d20025524047a4008c00e0ac01c1380382301903e02206c0640b808813 15 32767 6 63 11 2047 23 8388607
def cc_33_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1494a2d20a8ef9187c803d61de016e19d704138005b31abf355f802e2356a0ea02a415da001500007c0833161528c8e363f10180f0bc085b062590059a81a240d00000d 0x15855b8036b5006d66ac0ac557d1b80462f00ab510074ba01e574024ac8079550092a202218801c2d00884801106400e0a80440d56656fac8ace02b1ac0563180ac5b0076de00edac01db3803b630076b600ed5c01da180ca6f0194d603299c0653180ca5b0194ae02a93c05521803a3f00747600e8dc01d198089620112b402250801c9d00892a0110df5881b80443580686a0110ce01a198044318088620110b60221680442bd5e05600b0860161080441780482e01105601e0a80441380782601104601208801c0ed7656fae8acf5cd1aeb8a31d6e45b0076df5b0db801db5803b6a0076ce01ad9801db1803b620076b600ed6801dabd6b35600769e016d3801da6803a6f0074dc00e9ac01d33803a63ad24c400e96eb412d003a570074ac00e92401d21803a4101f2de0525ac07cb38149630292b603e55c07ca781494300727e00e4f401c9d80493900726f59c4d401c9980393100725e00e4ac01c948039270072469fc48408c358118630230b691c168de02b0118430070775740e401c1980383100705600e0a401c118cb02101f03604604c036bb006d660076da016da401db2805b6100769a0269f80353b009a6eaa24d802699804d3255025400b47c0365b4024b48099650092c20124a406c928098690150c35340a4036b7003b4d00768a01a99aad123005a3ea9805201b17801d36805a690074ca01698403cb680496900f2ca0125840443480886100dafc01b5b8036395594700076fa016de401dba805b7100769a01a9faac13e006a7600d4e801a9b803533005a3e00d2fc0365f40b4be00497900d2ea01a5c8024b880d9700092520364940343c80a871a960520375f2a923255245caa48dc02717801d36805a690074ca01698401d2280796d0092d201e594024b08088690110c20271bc03633d5645faa28bb55515eaa22a803a6f00b4d60169a401d33805a6300b4c200e97c01d2e805a5b00b4b200e95c01d2a805a5300b4a201692c01d2381696f00d2d601a59c06cb181695f00f2ba03656c024ac81695700f2aa03654c024a880d94b01b28e0164bc01c9580392700b24601a1ac0543180a85b0110b202a14c0442880a84b48c0946ec11801c1580582301503602a04c04eb700dd6daa48ac00e97402d2c803a5500b4a201e574024ac8079550092a202216404428806c6a0138d201b19806e30806c5600b4b201694406eb7d5156e013ad601b5a804eb3806d6601bac603758aa8237003a6f00b4d600e99c02d31805a5b00b4b201692406cb780996b0132ce03658c06caf80795d01b2b601256406cab80795501b2a601254402c9780392b00724e01648c04c3580a8630150b60221640542980885100705601608c0540d80a81301bade03759c01db7805b6b0076ce016d8c02dad803b5700f4de01e9b803d35806a6a00f4ce01a99803d3180da6200f4b603696803d2b807a5600b47e0168f801d1d803a3a00746e00e8d802d19805a3200f2de01e5b8024b58079670092c6036588024ad80d95a00f2ae01e55802c9f80593e00727600e4dc024998059320150d602a18c0542d80d85a01b0ac00e0ec02c1980782b00f05201e08c0441080781b00f03201204c054088089600310d80221a004c32008860a988e00469f0065380089700310f801a1e00343a008870a9aadf52d59c01db7805b6b0076ce016d8c02dad803b570194de0329ac0653380ca630194b603295c02d1f803a3b00746e0168cc044b100895a00b2640224880443781886e0110d601a1a8044338068660110c60221880442d80885a0110ae06215802c1980583201105e0120b80441580782a01104e01e09804411804822ab6adf55d59c01db7805b6b0076ce016d8c02dad803b5700769b54c9b80353354f25600b47c05a5bc06cb581696701b2c603656c06cab80593f00727600e4dc02c99804929a9c24a02a1ac0543180a85b48a0b46e815801c1d805833a9405202a06c05409806d7600dacc01b1e804e39009c6a0138d002718a9fa305414580074da00e9a401d32803a6100749a00e8c406cb68049690132ca01258406ca6d3c14c0092834e450004c3480a861a6c0834b4100036b7003a4100747a00e8e401d1a803a3103727c01e4f403c9e00493900f26a0364c8024988049300110720220c4036bf006d6e00d8f401b1e00363954747000d8d401b18801d3e803a790074ea00e9c401d26803a3100d2fc0365f407cbe00497900d2ea01a5c8024b880d97001b29b4ec530024a0d3814000d0f202a1c69a020d2b040a808c8036df2a01ac00f96c01b2c00271baa022f003a5d0074b200e95401d2881b95e00f2ba01e570024ac80795501b2a4012544024a80088590110a20275bc036b3d4535ba7e6b5510d5ea19ab003a6f0074da00e9ac01d33803a650074c600e96c01d2b803a3f00747a00e8ec01d1c803a3700746a00e8cc01d1880f96f00d2d601a59c06cb180d95b01b2ae03e4fc03c9e80d93b00927203e4dc03c9a80d93300926200e4bc01c9580392700724601a1ac0543180a85b4880b46e41580541d8088390150660220c401c1580382301503602a04c06db6806b6a00d6cc026d94035ad003a5d0074aa0360f806c19009b6e01b6db500d5401d1e803a3900746a00e8c403c9e80493900f26a0124c40441c808831 17 131071 7 127 11 2047 23 8388607
def cc_33_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xe10aea2cf5101a409c31e60032c96f43c29519c9a1e176cee3b74c4b32e99704c88659d52b03d1586723135c6936f068660ecb05c302e000e12070000860040002000002 0x9b6eb126db620d5402daa4dd34eb0c69b6148e801d1c80793db062740124e40249c58213600f26a01e4d002498d8103a0110720220e2bf81b008831b2a8dc0271aec9a31d90462b1c6df630db804db5806b6a0136ce01ad9ac51b1d7e36200769e00ed3801da6803a6f0074d600e99c01d31803a4f00749a00e91407cb780996b0132ce03658c06ca780d94301f27e01e4f406c9d80493901f26e01e4d406c9980493100725e00e4ac01c938039230130d604618c08c2181183b0110720460cc0441880382b00704603e06c06c09807b6c0296d0052d9003db057c35400b47000e8d003c9e00493000fade0535b803eb5806d6a00face01b59803eb1807d6201b6de026dac04db3d7b36300f6be01ed6c0a5ac807b5700f6a601ed4401d37803a6b0074ce00e98c01d2d803a5900747e00e8ec01d1b803a3300f2de01e5b8024b58079670092c605258801cab8039560072aa01e4fc03c9f00493b00f26e0124cc0a49900392b00725400e49c01c930039230130d604618c03c2d80885900f0a601e14406c1d81183300705600e08c03c0d804813011adc0235b4055ac80ab510074aa00e8f80551900795d0092b201e554024a88088320158de0271ac04e3380ac630076de00edac01db3803b6300769e00ed3801da5803b4700768602ad0806537809a6b0134ce03298c0552780aa4b01548e02a90c01d1f80ba3d00747600e8dc01d1a803a330112c402250801c9d00892a0110df5e41b80443580686a0110ce01a1980443180886201109e02a138044258088470110860221080441780482e01105601e0a80441380782601104601208801c0e803d6f007adc00f5ac036b5003d67007acc00f58ed72b1003c5eb586de026dac04db3d973630076be00ed6c01dac803b570076a75f4d4401d37803a6b0134d400e99c01d33003a6300749200e8fc01d1f003a3b00746e00e8ce8011900f96f0132d602659c0a4b180395faf42ba00e56c01cac8039570072aa00e54c024a880f93f02927603e4dc0a49980392f76225a00e4ac01c938039250072460261ac08c3180385b0070b200e14ebc02881183b02306600e0ac01c1180f81b02302601b5d8036b3009c69ade8c35c116404dbf003b7a00d6ec00edc804db7003b6d0216d800eda801db4803b680136cc00ed9404db2003b620076c200ed8002da7003b4d0074fc0269c801d37003a6d0074d800e9a401d32809a620074c201698001d24803a4101f2da0125a404cb280496100727a0124e40749a80393100725203648404c3480a861acc07200e0c401c148ce02100b8b800ed3002da4005b440076800168e001d1a006d7e00dadc01b1e6baa38806b7e0076fa042df001dbd003b790076f001add801dba806b740076e400edc401db8006b6e0076d401ad9801db1005b4e00769a00e9f801d3e803a7c0074f200e9d403539003a7100b4e000e9b803531003a4900748201a5f807cbe80f97c0092f201a5d4034b90049710292e000e4f40249c80e93500726200e4a406c908068790150e35900e401c1880382919804201b5c804eb5006c7e0078fa0431f001e3d006c760078ea01b1d001e39003c6a0138cc00f174035b5009b6600d6ba00ed3801da6803b4c007694016d2402da4003b4600d68a016d1001da1003b4100768000e9f803539009a6a0074cc00e94401d1e806a3a0074720168e001d1b003a3500746800e8c401ca680494902128a00e5040349e80493901f26a0124c401c9480d9210130d40261980542480384101507201a0c401c1480a8210216d800eda004db2003b600076b00169a001d32003a543800a801b5e80863f003c7d0218f800f1e80363b003c7500d8e800f1c801e35010c660078bb5bcdaab91b3006b5d00769c00ed3401da6003b4a00b692016d2001da3006b4500b68800ed0801da0803b400074fc0429c808535003a660074a200e8f40851d003a3900b47000e8d801d1a803a3400746200e534024a481094500728203e4f40249c80f93500926200e4a406c9081a86a37e0cc02a12401c2080a83901506200e0a405410810c6c0138c800ed3002da4005b440076800168e001d1a57067e013af40431f801e3d006c760078e400f19408632003c5d01b6fc01ade8035bb56f372007694016d2402da4003a7e0214e400e94406d1d003a3900b47000e8d801d1a803a3400746200e534024a480d9450072820364f40249c80d93500926200e4a406c9080a84900708202a0e40541880382901504200f5a408637009c5e0136d2042d8401d36803a690074ca00e98403cb680496900f2ca01258404434808861007ade00f5b801eb6809c6f00d8ce04317c0862e810c57ada8aa01adac085b4810b630216c2042d6c02dac805b5300b6a2042d2c01d37803a6d0074d600e99c01d32803a630074b600e96401d2b803a530074a200e92c01d23803a3f00746603e5bc034b58069670292c603e57c03cae81095b0092b203e55c03caa8109530092a205252c07ca380f93f02126600e4bc01c9580392700724601a1ac08c3181085b0110b204214c0442881184b0350946f81180841980382b00704603e06c08c09810d6f021adc0275ac036b5009d6700dacc04358c0beb1003c5e0136d6042d8c02dad805b5902169200e9bc01d35803a670074c600e91401d1980f96f0132d602659c06cb180f95f00f2ba03656c024ac80f95700f2aa03654c024a880d93f01b26600e4bc01c958039270072460261ac08c3181085b0110b204214c0442881083300705600e08c07c0d80d813007adc0271b802e2f003a6a00d4cc00e95401d22805a3e00747a012564024a88088590110a20275bc036b3806c6b0218c604316c01db7803b6b0076d400ed9c035b3003b630076b600ed5c01da7805b4e00769a00e9bc01d37003a6d00b4b601696802d2bd6a25600b49e01690c01d1b803a3600b46a03e5bc034b58069670292c605256c07cab80f94f02128600e4fc01c9d8039370072660164bc02c9580492900b24e01648c0249080686b0170c602e16c0d42d1bd05601708600e0ec01c1980582b01505201608c02c1080b81b0170260271ac08631803b6f0076d600eda801db3806b660076c600ed3c02da7003b4d00b4de05e9b802d35805a6700b4c601698801d2a805a4300746e00e8d802d1a80f96f0132d602659c06cb180d94f01b28600e4fc01c9e80393b00726e03a4d401c9980592f00b2560124a402c938059230092420261ac05c3180b84300707600e0cc02c1580a82900b04601608405c0d80b81301dade03b59c08635810c6301b8b601edbc03db7007b6b00d6d401ed9c035b3007b630296c401ed6c075ad007b5700f6ac016d3c02da7007b4300b68400e9bc01d35803a670074c600e96c0752d003a570074ac00e93c01d21803a3f00747c00e8ec01d1c803a3300946400e8c403cb780496b00f2ce01258c024ad80795700f29e01e538024a181094200727e00e4f801c9e80392f00725600e4a801c9480392700724c00e48c0249081186b0230c603a16c0742d00e85602108601e0ec03c1c80783301106200e0ac01c1480382302104201e06c02409808960ac20d80221a004c32008860abe0a800edf002db800fa7c0194e00225c2b283e00687800d0e80221c0046b7008d6dac28bb58d154055ac803a5500f2ba01256403caa8049510110940220c80362c008850 17 131071 7 127 11 2047 23 8388607
def cc_33_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xb102c40b00655b95025018e194fb53013854e0114945011403738dc03214c8024389001b246c015185401404443110034408141430500005 0x59d1240078dc00f1a404e31003c610078bc00f166cf229003c5100b8a001ada8035b3003b4e00769200ed0aca1a0806a6a0074cc00e97801d2cd9c2520074a200e8fa8111957c14d00728aecc4b401c92805c50b34ce164518001db4585360b326a800e8d001f3f006e7a007cf201b9e001f3b009e72007ce36a59c001eb7006c7a00d8ec00f1b801e34803c62b268c364118001db75a836db4e6d800eda801db4803b680076cc00ed9401db2003b62b486c35f8d82cf9aad9b35400d69c01ad340353d003a760074b200e93a80921003a3db3047400e8e402d1c003a3600746a00e8d001d18d7b16d0072d200e594024b080e93d00927203a4d402498bb212d00724a00e1a40543080b8390170620275b8035b5006b66b2c6aa00e956ca23258d37c00d6e800ed30035a4003b4400768001692001d22592455b1e6da01ada8035b3009b6500769a01ad2801da3003b4500768800e936c8925003a4600748b63d1c001e30009b78b126e001ad9004eb758956d0136d3634d8401dac803b510074ba00e95403cae80495900f2aa0125440442c808851b128f80271d002db258b35c00d6980168e006c9c00f93402307161cd3002d1c58413802d26802e0e00c41a58735400b6a805a4d00c41a58435400f2680320e2c001a016a5400947805a4a008c140128240176a80324e008c9a018a540114780624a2c0014012824 14 16383 6 63 11 2047 23 8388607
def cc_33_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xc718a83e8e346d426d006b046a81668864845b925b80558c5580548254805088313f2c0a1c9f1c801c80158e14030c8f0c010a83058a05800580058004030008 0x2e0137006a6a00d4cd6fc98803d27007a4d00b47c00e8e801d1b005a3200f2dc03658803ca680794500b27c0164c802c9680592600b24a0164900441480882100f03202e04406e37809c6b0138cf70d18c01db7805b6b0076ce016d8c01da7805b4b00768e016d0c03d37807a6e00f4d601a9a803d33806a6600f4c770498803d27807a4e00f49601e91c03d21dbe24200747600e8e803cb780796e0092d601e59c024b1c7916200f29e01252c084a500794700f28c01250c02c9f80593e0072760124cc02c9900592f00b25c0164b404c3580b86301709602e10c01c1d80583300f05601e0a403c1180882100f03601e0640240980b8110158de0271ac04e3380ac630076de016dac01db3805b6300769e02ad3802da5803b4700b686016d0806537809a6b0134ce03298c0552780aa4b01548e02a90c02d1f805a3d00747600e8dc0651a805a3300b2640221bc0c43700886b00d0d402219c034330088630110c402213c0542700884b01108e02210c0442100882f00905c0220ac03c1500882700f04c02208c0241100581d0218de0271ac04e33dc84630076de016dac02db5003b670136cc016d8c01daa803b4fad069c016d2c01da3805b4300b6840169bee3137005a6b00b4d401699c03533005a6300b4c400e95402d27dc524e00b49601691c02d21805a4202d2de0265ac04cb3c7816302d29e04252c084a3bfa14300b27e0164f401c9d80393756e26a0164cc02c9780592d00b2560124a402c93dbd12500b24601248404c3580b86301709602e10c01c1d80583300b0576f00a402c1180582101703602e04edd23e5b645cb706b0016922d91a25ab470b708b961914001dbc003b70a0e48000e8f002d18005b5400927001e4d00441c009c6e0138c400edb801db15b634eb0c69a00e92401d20803a3d00747200e8d401d1880793d00927201e4d40249880883901106201b5e001eb85b45689ba8b96a8dc2d89a0003a5c00b4a14188c007cae0149500230a0016d52d91a6586458b628a96c0df002db2005a3802927003e4d008c1c003c6f0078dc00f1b404db7806b6b0136d201ad9c04db1da9361b7269f6dcd2eda9a4db3347b5e6875f8d0401d37803a6d0074d601a9a801d33803a660074ca00e92c03525003a4900747e00e8f801d1d803a370074674148c804cb780696b00d2ce02658c07ca780794d02929601252407ca380794502928601250407c9f81493b01f26e0524cc01c9780392b00724e00e48c0343580986302309602212408c218088410230760460cc01c1580382301f03604604c01e37003c6a0078cc02718803ca680494900f28a01250404424808841013cfc00f5f8036bd003d76013ae400f5a6d6ab4003d65007ac800f178035bd003b52b2a6a001a9e801d3b003a6900b4d000e99401d32003a490092d203659406cae8039590072aa01254406c968039250170d200e16405428dab45ab548ad68cd9401dad003b5600d69c01ad340352d003a4ea0848400e8f6cd11d003a3600746a00f5e003628003b540078d400f19801da4806b4100749200e8fa8191900794d00929201e514024a0bb412d00724a02212404420da2354b426a805a4e001c9a5a0464b1a6f8016d92d31ae003b4cb0a49000e9100249c5a513401507005ed72d11a65a1134b46ae0017582c9228003b58b406a001ad32cc91c003a34 16 65535 7 127 11 2047 23 8388607
def cc_33_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xa881d3a169b054590a1c250612467b23008f0546a1e3501119277633aa21b73cb0d6491e9b130d5066a80340299c089c644512135e838c41c000a0805000084004000004 0x10c6cba88c0042d52ea234010c640218a8016d5005c1c005a540114780275b804db7005b5500b6a8042d3aea1a6805a3900f27a0124e403c9a8049310350740220e40441c5dc03601106205a9b00253000796402d2a80129a00b53200796c00b27800f5bc01eb7009c6e00b8bc026dbc035b5806b670136c6042d7eef1addd33590216af774d4eed9a8810b450074de0169ac02d35003a6700d4cc01696c02d2c805a4900747f5a88f802d1d803a3700b4660168c804cb780696b00d2ce02658c0b4af80795dbb42b60125640b4ab807955bb22a60125440b49f81093b02126eff84cc02c9780392b00724e01648c034358098630170b602216405c2980885101707602e0cc01c1580582301703602e04c08636809b5a0136ac016d2802d1d005a39bae46c0168c404c2d009856013adc04315404db7009b6200b6940168e402d18809d6e0076dc01ada8035b3003b620216aa042d3aea1a6803a3d00b47200e8d402d1880793d00927201e4d4024988088390110620275bc036b3810c6e00d8d604318eeb231010c5bbaa8b4043158085b7803b6e00d6d600ed8c01db1010b5bba66b4042d5c085ab005b4f00b69c016d3401d37805a6b0074ce01698c02d2d803a5700749e01692402d21805a4100747e0168ec02d1c805a3300b46205a5bc034b58069678fa2c719456c0b4ab81094f0212860424fc03c9e81093b0092720424dc03c9a8109330092620164bc01c9580392700b24601a1ac05c3180b85b0350b470815805c2180b83b01107202e0cc0441880382b00b04602e06c05c09805b4800768800e93006d24007a445ee48001252003ca22ec26e0094d40129997b93100ea5a01d4ac01e93803d26805a3e00747400e8d802d1900796e8f82c403a56803cab00794d00f28a0164f802c9900592d00b24c01649402c9200e85a01d0ac0220a4044108078190170220275bc036b3810c6f00d8d601b19ee8a3180ec5b01d8ae00edbc02db5803b6700b6c6016d6c01dab803b4f00b69600ed1c02da1803a6f0074dc0129ac02535006a670094cc01e98c01d31007a5b01d4b401e95c03d2b007a4f00f49c01e92c03d23807a43ba04840168fc02d1f003a3b00747400e8dc01d1b005a3300b46401e5bc03cb700496b00d2ce01258e3d8b100495b01d2b401e55c03cab00794f00929604252803ca38079460092860164fc02c9f00393b00726e0124cc02c9900592f00b25c0164b40343580b8630170b603a1680742b00b84b01708600e0ec02c1980782b00f05201e08c0441080781b00f03201204c05c08809d6f00dace02b1bc03635806c670158c602b16c0562b803b6f00b6d600ed9c02dad803b5700769e02ad3802da5803b4700b686016d0806537806a6b00d4ce03298c0652d80ca5701549e02a92c0552380aa4300b47e00e8ec01d1b805a330112c4022568044a500593201124400e18c01c3100885b0110b402215c0c42b00884f01509c02212c044238088430110840160cc02c1900882f00905c0220ac03c1500882700f04c02208c0241100581d013ade01b59c08637806c6b00d8cf78918eefa2d810c570076de00edb402db5805b6a0076ce01ad9801db2805b5b0076ae00ed3eb49a7005b4b00768e016d0c02da1003a6f0074dc00e9b402d2d805a5a00b4af76095802d27dd224e00b49601691c02d21805a4200b47e0168f802d1e81696f00d2d601a59e3d0b1c6415b02d2ae05a53c084a58109477f62860164fc01c9d80393700b2660164bc02c9680592b00925201649ee789280592300924201a1ac05c3180b85b4900b470415805c2580b8430070760160cc02c15dce02900b04601608405c0d80b81300b69805e8f002d18010b7cb966b8016d3002d24017a4400b69802a100036bd006d7600d8bc01b17402dbd006b760076ca042d7802da9003b4d00b694016d2402da45cc34600768a00ed1002da0809a7e00b4f401a9d802d39003a650214bc01694ae5127005a4d02f49801692802d24805a48b9248c0169140bd22005a4200b482016900074a680494901d28a01250402c9eaba13500b25a0124a6e189280492101709202e104054148058210138dc02718802db7005b6202169c05ed3401d26803a4500747a0168e401d1a805a3100f27a0124e403c9a8049310110720220c402eb7805d6e00bada026dbc035b5806b670136c6042d7c0bdaddc73590216ae05ed4c0bda8805a6b00b4d40169a401d33806a6600b4c601698401d2b806a560074aa00e8fc0bd1f005a3b00746e0168cc02d1900996f00d2d601a59c04cb181695f00f2ba05e56c024ac81695700f2aa05e54c024a881693f0212760424dc0dc9980592f00725600e49c02c9180686b0130c602e16c0442c80b8530110a202e0ec05c1980382b00b04602e06c05c09809c6b0218c6042dbc085b7009b6b00d6d4026d9c035b3010b6302f6c4016d3c02da7005b4d0074de0169ac01d33805a6300b49201690c02d2081696f0132d602659c06cb180d94f01b2860424fc03c9e80d93b0092720424dc03c9a80d9330092620164bc01c9580392700b2460261ac05c3180b8430170760220e405c1980883100705601608c05c0d80b81300b69000ed1003d265c424800f4896fc900024a400794400f4dc01e9b6e11275bf24200b47c00e8e801d1b005a3200f2da01e59402c9680492900b24a012484044148088215944a800e8d002c92008828 17 131071 7 127 11 2047 23 8388607
def cc_33_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0a168280a08067716978ca590a95e0e489e91a1242888635210117c6f5cbcc69f21922b60091515e504812aad436e8e5d03032896d41dcfc5e320db3c348406ad01a800640c0032 0x2ff9b2017b5c0076980124e00749a007934013adc016db8035b5006b6600b6c57f4d540bda7017b4d00747a00e8e401d1a803a3100f27b7f04e80249c80493803726c01e4d403c9a0049310110720220c402f3f003e7d013afc01b1e80363b003c6ac048d38011a001e33003c610136fc01ade8035bb009b720076dc00edb401db6003b6abfc6d37ecda001db300db6501b6c800ed8801db0803b6000d4f400e9e401d3b003a710074cc00e99401d2750924200747a00e8e401d1a803a310072da0125a4074b280396101f27a0124e407c9a8049310150d200e18405c1c80b83100b8c400e9a401d30803a4d00f29a01252403ca280494101109202210404eb1017b5d0074ba0179f801f3e806d7a013ae400f5aafcab4003d62007ac001ade801db55f836800d4f400e9e401d3b003a710074cc00e99401d2e803a5c0074a201694001cb680496901d2ca00e58407cae8049510150d200e18405c28814d6c00fac801256003caa00db6c00b6d001ed90085b0005a3800746801e4f002498005d6f00badc0135ac026b5006d67009acc01f58c02eb1009c6f00d8ce01f17c0762e807c5700f8ab7d8dbc035b5806b67bea6c601ed7c03dad807b5900f6ae01ed4c0a5a880eb4b01d68e00e9bc01d35803a670074c600e97c01d2e803a5b0074b200e95c01d2a803a530074a200e92c01d23803a3f00747600e8dc01d1980796f00f2dc0125ac034b38049630292c400e57c01caf00395d00929603a52803ca380794600f27e01e4f80249d8079370092660524c801c9780392b00725400e49c01c9300392300d0d604618c03c2d80785900f0a60221440742580e84a01d08c0460ec08c1980382b00704601e06c02409809d620118bc02ad64055a8803a5d00747c02a8c803cae80495900f2aa0125440443100385a0110900220c801c1500881a013ade01b59c05637806c6b00d8ce02b18c0562d80ac570076d600ed9c01db1803b5b0076ae00ed3c01da7003b4b00768e00ed0c055a100ca6f00d4d601a99c0653180ca5b0194ae02a93c0552580aa4701548600e8fc01d1d803a37007466022588044ad0089420072740224a802c318058620110b60221680442bdf305601109e02a1380442580884701108602210801c1d80383a01105e0120b80441580782a01104e01e0980441180482200703a00f5bc02eb7003d6d0138de01b19c01e2f803c5d0078af83d157071b7806b6b00d6cf830d8c01daf803b5bc066b200ed5c01da9803b51bf46977dcd1c01d35806a6a0074d200e99c01d33003a630074c200e95c01d2b003a5500749600e91c01d1f803a3e00747600e8dc01d19d0823201f2de01a5ac034b38149630072be00e57401cad8049590072af7d055401ca980395102929603e51c07c9f81493b01f26e0524cc01c9780392b00724e00e48c034358118630070b77c816401c29803851023096924128e182301183b02306600e0ac01c1180f81b02302601b5bc036b3806c6b00d8d401b19803631809c5b0076d600eda8035b3803b6600d6c6026d6c04dad009b570136ac016d3c02da7005b4d0074de01a9b802d35803a6700b4c601698802d2d805a5a0074ae02695801d27805a4900b48601690401d1f805a3b00b4720168cc02d1880696f00d2d601a59c034b180995b0132ae04253c084a181093f00f27a0424ec0249c81093700f26a0424cc0249880592f00725600e49c02c9180686b00d0c602616c04c2d00985601708602e0ec0441c80b83301106200e0ac02c1180b81b01702601b17c0362b806b5f00d6b601ad5c035a9809b4b01368e00e97c02d2d803a5700b4a601692c01d23803a3f00b47600e8dc02d1980495f0072b601255c024a980494b00928e0124fc0249d8049370092660124bc01c9580392700924601a16c0342980984b01309402611805c1d80b83300705601608c0240d80481300d8dc01b18804e2d009c5600b6b4026d5802537006a6a00d4cc01298804d2d009a5600f49c01e93402d1f003a3a00746c0168c8034b70069620132b401e55803ca680794500b27c0164c802c9680592600b24a01649004c2d00985601105202208403c0c80b81100dade01b59c03637806c6b00d8ce01b18c04e2d809c570076de016dac01db3805b6300b6b6016d6801dab809b5600769e016d2c01da3805b4300d4de0129b803535803a6a0074ce00e99802531804a6200f4b602696803d2b807a5600f49e01e93803d25807a4700f4877b890802d1f805a3e00747600e8e801d1b803a3600b4660168c8034b780696e0092d601a5a8034b38069660092c601a588024ad80995a00f2ae01e55803ca780794e00929604252803ca380794600928700850802c9f80593e00727600e4e801c9b8039360092660164c802c9780592e00b25a01a1ac0343180985b0130b402615805c2580b8430070760160cc03c1580782900f04602208403c0d80781900902602e04403637006c620138b402715802dad009b5600d4dc01a98804d2d007a5600f49a01e91402d1f005a3200d2dc01a5a8034b30049620132b402655803ca700794d00b27c00e4e801c9b0059320130b402615803c1480b82101703202e0440362f806c5700d6be01ad6c035ab806b53013696026d1c01d2f805a5b0074ae01694c02d25805a4a00748e02691801d1f805a3b00746e0168cc034af80695b0072ae01a54c04ca580794700f27e0424ec03c9bdec13300b25e00e4ac01c9380592300d0b601a14c04c2580984a01308c02e0ec05c1980382b00b04601e06c05c09806d6f00dace01b1bc03635806c6700d8c602716c04e2b803b6f0076ce016d8c02dad803b5700769e016d2c01da3805b4300d4de01a9ac03533806a630134b602695c0552780aa4b01548e02a90c02d1f803a3b00746e0168cc034b500895a0112840164c801c3580386a0110b60221680442b80985601109e02a1380442580884701108602210802c1980583201105e0120b80441580782a01104e01e0980441180482200b03a01b5bc036b3806c6f00d8d601b19c03631809c5b0138ae00edbc035b7003b6d0076ce00ed9402db1805b6200b6b6016d6801dab809b5600769e016d2c01da3805b430074ce00e99801d32805a5b00b4b401695c04d2b005a4fbe049c01692c02d23805a4300b4840168fc02d1f005a3d00d2de01a5ac034b38069630132b602655c0b4a781094b02128f00050c02c9f80393b00726e0164cc02c9780592d00b2560164a802494def12800b24e01649af6892deb12400b246012484034358068630130b602616804c2b00b84b01708600e0ec02c1980582bbd405201608c02c1080b81b01702601b5bc036b3806c6b00d8d401b19803631809c5b00b6d6016da8035b3805b6600d6c6026d6c04dad009b570136ac00ed3c01da7003b4d0074de00e9b801d35803a670074c601a98801d2d809a5a0074ae00e95801d27803a4d00748a00e90c01d1f803a3d00746e00e8d401d1980696f00d2d601a59c034b180995b0132ae03e53c0a4a481494302928203e4fc03c9e81493b00927203e4dc03c9a81493300926200e4bc01c9580392700724601a1ac0343180985b0130b402615808c2181183b0110720460cc0441880382b00704603e06c08c09805d6f00bada0135ac026b4806d6700baca01b58c026b0807c6f00f8da01f19c04e32806c5f00d8ae01edbc03db5814b6900f6ce01ed8c03db0806b5f00d6b601ad5c035a9809b4b01368e00e9bc01d36803a6b0074d200e99c01d32803a630074c200e97c01d2d803a570074a600e92c04d25003a4700748c00e8fc01d1d803a3700746600e59c01cb300396500d2be01256c034ad00695700d2ac01254c024a580794700f27e01e4f80249d8079370092660524c801c9780392b00725400e49c01c9300392300f0d60221a403c3180786100d0b601a14c04c2580984a01308c0460ec08c1980382b00704601e06c02409806d6f00dace01b1bc03635806c6700d8c602716c04e2b803b6f0076d600ed8c01dad803b5700769e00ed2c01da3803b4300d4de01a9ac03533806a630134b602695c0552780aa4b01548e02a90c01d1f803a3b00746e00e8cc034b50069620112b4022528044a100393a0072640224a80449100586b00b0d402216c0442d0088570130ac02213c0542700884b01108e02210c0442100383b0070740220bc0241700882b00f05402209c03c1300882300904400e0740362f806c5700d6be01ad6c035ab806b53013696026d1c01d2f803a5b0074ae00e94c01d25803a4700747e00e8ec01d1b803a3300d2be01a56c034ab80695301329602651c07c9f80a93b01526e0324cc01c9780392b00724e00e48c02c2d80685700d0a602212c04c2500984701308c02a0fc0441d80a83701106600e0ac01c1380382301903e02206c0640b808813007ade00f5b802eb6803c6f0138da00f19c01e32806c5f00d8ae00edbc01db5803b690076ce00ed8ef41b0806b5f00d6b601ad5c035a9809b4b01368e00e9bc01d37003a6d0074be00e97801d2d803a590074a601a94801d28803a4b01349400e91c01d23003a3f00747600e8dc01d1980396fbce2da00e5ac01cb48039670072ca00e58c024b080695f00d2b601a55c034a980994b01328e03e4fc0a49d80f93702926600e4bc01c9580392700724600e1b801c358038690070c600e18af3030de506000d0b601a14c04c2580984a01308c0460ec08c1980382b00704603e06c08c09805b4cbae4b800e8f001d18006d7a00daec0271a804e33006c5e00d8ba00edf402dbd006b760076ea042d7802da9003b4d00b694016d2402da45e334600768a00ed1002da0803a7e0074fa0169a804d33010a5e00b4bb75897002d2a805a5200749c00e93401d26003a4500b48401690402d20005a3e00b47a03e534024a480f9450092820164b402494dd11250092420261a804c3300b84901708202a0a402c10810b64bc26b8016d3004f3f006d7a00daec0271f80363d006c760138e400edf402dbd006b760076ea042d7802da9003b4d00b69200ed1402da0803a7e0074fa04297802d2edd525c00b4aa01694af0127005a4dba649801692802d24805a4801b48c01691406d22005a4200b48201690002d1f005a3d01f29a01252407ca280494100b25a0124a40749280492101709202e10405414805821 18 262143 7 127 11 2047 23 8388607
def cc_33_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e80c583a0254e538728038a15bf0cdf806e82b6a15875cadac5405a529d0f3469bc2bd21561077683b801c430dc0c6e00320a18020ba0c4f1c04c601c100e00000e0000 0x220e30fab7009c6a0138cc036db804db5009b66c3c6c403e8f405d1c80da350174620324e40541100a812c48cfc0275e804ebb00dc7e0138f40271db11a39011b4d017692036d1405da080da4d0194920369140652080a9720152940225200549900a922c400fc01a1e80343b00a8720150ca4681900542f00a85d0390b80160f801c1d00383600b0640120b80541680d82c01505403609805412e1d02400904402a07731ab7009c6b0138d402719b30a3180db6fcc06dc026dac035b5009b6700d6cd974d8f1f1b15fa26f0134d602699eef931d6e24fa184878cc8fc01d1e80da3b00b4720368dc01d1ae2a23300b46323c5bc04cb580996701b2c603653c06ca180d93f88627a0364ec0249c80d937c4e26a0364cc02498bb512f01b256d0449c06c9180986b4dc0c655c10c06c1de25039c380664f00c4820158cf0230ae03603604c0863e005c5cc3469004296001d2a005d7800b8b80429c001d26010a400150a00371f00262e61734801b2b001e550026bc004c5c01b2e001e53006ca0006b6a00d6940269bc03535809a6900d4ce02698c08530e1924f00749a04292c02d24e1824700748a04290c02d2080996f00d2d60265a4034b380996301b2c385853c03ca680d94b00929385451c03ca280d9430092820424bc06c95b3f12701b24601a1ac04c348098630150c202a12c0442480a84301108202a0ac0541180a81b01502601f5bc06eb7007d6b00dad401f59c036b3007d6300fac403e9bc04d35809a6701f4c601e97c01d2e807a5b00b4b201e95c01d2a807a5300b4a201e5bc03cb700496b00f2ce01258c06cb100792f00f25c0124ac03c9380492301b2440261ac0543180785b0110b201e14c03c2880a82b01504601e06c03c0c8048130150220235b8046b6803a5d00b4b200e95402d2880795d0092b201e554024a88088220176de026dac04db380bb630194de0269ac04d3380ca6301747e02e8ec05d1b80ba330112c40224c80449100886fc240dc0221ac0343500886700d0cc02218c0443100883f00b07c0220ec01c1d00883700706c0220cc02c1900882f00905c0220ac03c1500882700f04c02208c02411006d6ac28ac4026daafb937809a6b0134ce04298c01d2e805a519182de0265ac04cb380d963c262ba0125440849780d92b67824e03648c04c3580a863c220a202a0ac0541180a81b0150260175ac02eb4803c6e0138bc05edbc0bdb5dfb36902f6ce05ed8c0bdb0809b5f00d6b601ad5c04da9803a670074ca00e96c0352d003a570074ac00e94c01d22803a3f00747c00e8ec01d1b803a33a1646403e5bc03cb681496b0092d203e59c03cb28149630092c202657c034ad8069570132a603e4fc0a49d80f93702926600e4bc01c958039270072460461ac044348118630110c201a16c04c2981183b02306600e0ac01c1180f81b0230260179f801f3e806d7e007adc00f5b001eb3005d640138fa01b1d401e36809c650138aa01ade801db560a36800d4f400e9e401d3b003a710074cc00e99401d2c805a580074aa00e95001cb6804969bec2ca00e584024ac80f9550150d200e18405c2c80984a01308d8211a002db4003b600074680179f801f3e803d6d013aca01b1e80363b003c6ac128d381d1a001e33003c610076d4016da402db4003b660076c400ed8401db0009b5a0136ac01ad38035a6806a7a0074f200e9d801d38803a660074ca00e93a85121003a3dc1a47400e8e402d1c003a3600746a00e8d001d1880396d0092d37d459401cb080f93d00927203e4d40249880a8690070c202616804c2b00b83901706201b5b804e2ae0b3550074aa02612804c23003b4000b47000e8d276a36809b5a0136ac00ed2801d1ee0823a00746c00e8d404c2d009856bfa8c805ed700a49c00f9340078d1805162fe9ac009d6e013ac401b19afea2f003b59bfe69200e97401d2a80795d0092b201e554024a88088590110a20275bc036b3e0a46e00d8d782518f03a3160245bc008b57e115a761b7805b6e00d6d6016d8c02db160635bbf66b5814d5f021ab003b4f00769c00ed3401d37803a6b0074ce00e98c01d2d803a5700749e00e93401d22803a4300747e00e8f401d1b803a3500746603e5bc034b58069670292c605256c07cab80f94f02928603e4fc03c9e81493b00927203e4dc03c9a81493300926200e4bc01c9580392700724601a1ac08c3181185b4940b471015808c2181183b0110720460cc0441880382b00704603e06c08c09dff3640076980275b804e37009c62c026aa00ed3401d26803a45 17 131071 7 127 11 2047 23 8388607
def cc_33_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xb16b5d16b80d48aa90152029055200a38347027c4c5a8878f052a0a041407d94fb01f213a505ed8a9510b21339201814b01a381c6038007000038000 0x1b1ac03635006c660136de026db806db6e5c35501369e026d3804da6809a6f00d4d601a99c04d31d6f24fa1a4879608fc01d1ee5623b00b47394c8dc01d1ae4b23300b4620265bc034b58069670132c603653c06ca1e4813f00f27a0364ec0249ce4613700f26a0364cc02498bb612f01b256d0849c06c9180686b0130c656010f2281d808839c7e0660220c4830158d20230b003603604f1d1be006b740216d801ad931b9ae005b5cc728f801b1d31b22e63c364007698016d2004da2003b4000b47000e8d31d2be010d6c0138f00271a004dbc6393700136d8026da0035b2005b600076898dd5b806e3763646200d6d401ad9b1a9aa80da4a00748c00e9171eb3f009d7a013aec0371f804e3d009c76c768e58e0df801dbd006b760076e400ed94085b200db5e0076bb8d0d7002da7003b4d00b69803692801d2480da4800748c00e91401d22003a4100746c00e8d406ca680d94901b28a03650401c9e80493901b26a00e4c406c2481184101507200e0c71813e006a749a24d801a9900bd2e00d928c5a248016d2001da262f27c00d4e800e93002d24009a4400b4800364a31609263057c9a2ad80271e004e34009b78c5e6e0026db004db4006b640076c00168e001d1a62d56e0138d402719806db7009b6a0136cd8b0d8801d1e805a3900746a00e4f406c9c80793501d26202e0e405c18e3267e013af40275d806e3f009c7a0138ed8c51c801da6805b4a00b692016d2006da3003b4501b6898b89f802d3d006a7600b4e40169966793200da5e00b4ba05e97001d27003a4d0074980168f802d1e80d94d01b29203651406ca080592d00b2540124a406c9400592601b24b8ac4900249080b84901708202a0a402c10807b6e00f6da026d3804da1003a3d00b47200e8d402d1880796d00f2ca01e53806ca100793d00927201e4d40249880d92a00f24c0220e404418809b5b0156a602e97c04d2d809a570174a602a8fc0551980795f0092b601e55c024a980793f00f27c0124cc0549900792f00925602e4a803c9380792600924602217c0442d8088570110a60220fc0441980882f01105602209c0441180781b00f02e01e05402409809c6b01b8c601edbc03db7007b6b00d6d401ed9c035b3007b63c526c403e9bc04d35809a6701f4c603693c06d21807a3f00747a01e8ec02d1c807a3700746a01e8cc02d1880796f00f2dc0125ac03cb380496301b2c401e53c03ca700494301b28401e4fc03c9f00793d00f25e0124ac06c9500792700f24c01248c04c3581186301b08601e0f803c1d80783900f06601e0c804418e2803001f05603e08c03c0d804813011adc0235b404dac803a5d00b4b200e95402d2880795d0092b201e554024a88088320138d602b18c05db7809b6b0136ce02ed8c055a780ab430194de0269ac04d3380ca6301549e02a90c05d1f80ba3b01746e02e8cc044a100886fc4c0dc0221ac0343500886700d0cc02218c0443100883f00b07c0220ec01c1d00883700706c0220cc02c1900882f00905c0220ac03c1500882700f04c02208c0241100881dc440f801a1d08e0360068640390b80360b30f812008948c420f801a1d00342400d82cc3c0498895f08e2b6009c780138d0026de3109b8006b64 15 32767 6 63 11 2047 23 8388607
def cc_33_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xd44c2a1c14dc16e0370180ebc1581ac016009c54e0240d20088244020090005c92e0170080e4001820b045022801400904402008 0x1b1a803633009b6e01b6da026d971e11e80da3501b27a0364d404f3f006d7a00daec0271f806e3e80dc7c00d8f401b1d804e3a809c740136fc036df72f9b2e5e3640136bc026d7404dae006b4e00d69a01ad331d92680da4901b48b8c490401d1e805a3900746a0168c406ca680d94901b28a03650406c9e80493901b26a0124c406c24e2304101507202a0c403635006c660136dc036db404da7009b4dcb647b9548d62a09ee4713500b6b996d1931c9be65a364cb26b8016d332b924003a44ca446995cd3002da0003a44caa6c8016d3001d1e651230ca80819409532911e00f92400b4719408d002d1c00fa3400b691944d131793e64f264c9c4b800e93006c9464d124c9805115119006dbe64a364c926b8012d3006ca4007944c8e6c8012d3003c9e00d9300112800220e00441c0088380112918841f32203264305cc840799040d006c16640024 13 8191 6 63 11 2047 23 8388607
def cc_33_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x8209bacc9d404e902748039a15ac42cd9159da2ce01600eb0005643aac0d4620a30051802743139029c014a47a3a311c028d8143079bcb89f7e2fc0174107290046a0004 0x1b1a80363300db5a01b6ac01ad38035a6811a3d0174720468d405d1880493d0092720124d40249880a85a01b0ac02a0f40441c80883100daf401b5d806e3500dc6600d8bc01b1740a5a6e9034902968ba34d0402526804a4a00949201292345923004a45d10488f8c5f8024bebe117c0092da0125a806cb3004965d042c8036578024aec7015c80829c01253403ca600593e00927ba044f001c9d00393600926b9fc4d00249900492e00925a0361a806c3300c8490190820120680540ce7e01800902c012044044a001c8440112c19e815006f38009c60cf46a802a16004418006d7a00daed9f11ab3da33006c5e00d8ba046d3405da4811b4501768204693406524811a4501948202a5c8054b500a9520152840225000549d00a92a0150d59e41980342900583e00707400e0d802c1900482e01505407a0980241100a81d013ac402317804da8803a5d00b4b200e95402d2880795d0092b201e554024a88088620110b40221200441900882a0110340275bc036b3806c6b0158b602edbc035b5806b670176c602ed6c05dab80ab4f0156860329bc03535806a670194c603296c0652b80aa4f01548602e8fc05d1d80ba37017466022588044ad0089420112740224a80442d80885a0110af9dc1580342180684201107e0160f80441d80383a01106e00e0d80441980583201105e0120b80441580782a01104e01e0980441180482201103a0225232203267505ccde0799b00d006c166680240112d00721b33982666e03ccd60680360b3338126443580150b00220e003635006c6600d69c01ad3408d1e80ba3902346a02e8c408c9e80c93902326a0324c40542d00a83a01107002a08803635006c66cde6b59b8d58035a7006b4d00b46a0464f40649c81193501926202a1680441c00885800d8d401b19b361ad66b35600d69c01ad3401d1c80f93d01927203e4d40649880a85a0150740220e001c11006c6a00d8cc036d6806dab006b4e00d69a0468f405d1c811a350174620124d40542d0088380110b001b1a80363366835acce6ac01ad38035a680fa3d01747203e8d405d1880c9390150b402a0e80441c00a82200daf401b5db3a23567246600d8bc01b17408da680bb4902368a02ed0408d2680ca4902348a032904054b500a94a01129002a4c8a503f00a87d2920f802a1b4054356710660150cb9c01900542f00a85d4d00b80160f80541ee6d03c00707400e0d80541ae6a03400b0640120b805416e6902c01505407a09805412e6602400904402a07404eb7806d6700d8d601b1a80363366145bdf26b78f8d6b7b1abee635600d69e01ad38035a6e0c26f00d4d601a99ef1131dc825bb2e4af5c493e87921ede23f00747bb508ec02d1cec923700746baa88cc02d18ca316f00d2d601a59e3f0b1c6615b89e2af11853e018a1ea313f88827ba644ec0249ce93137d2226b9f44cc02498bb812f724256d1449d4009180686b4e20c697816d2582d1c50562b40879e00ef3b01ce6503327e0624240ac6b81185b01b01c02601b1ac03635006c660138c602716c04e2d009c560138a6026dbc06db6806b6b00d6d401ad9c035b3009b650136c601ad6c035ad009b5700d6ac026d4c04d37806a6b00d4ce02698c04d2f809a5b0134ae02694eb8127d0e243c7a47e0368ec06d1be322330132de01a5ac034b38099630132be02656c04cab80995301b29e03650c06c9f80d93b01b26e0364cddb89780d92b68824e03648c034358098630130b602614cac82180d83bc480664200ac6b01185a01b01b0260371f0035ae009e7e00daf40271f806e3e80dc7c00d8f401b1d804e3a806c74cc46cb978d90035ae806b5c00d69c01ad34035a6003a4d00b49200e91402d20803a3d00b47200e8d402d1880d94d009292036514024a080d93d0092720364d40249880a84901508202a0e405418809d6f013adc0375b4035b5806b6a0136d201ad9804db180db6100d6ac0269bc03535806a670134c603697c01d2e80da5b00b4b203695c01d2a80da5300b4a20368fc06d1980996f00d2d601a59c04cb180d95f00f2ba03656c024ac80d95700f2aa03654c024a880d93f01b2660364bc06c9580d92701b24601a1ac04c3180d85b0110b203614c0442880d83320e05635008c06c0d80d81301b8f80271d006dbe009b5c 17 131071 7 127 11 2047 23 8388607
def cc_33_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xa385a105a100a1009a8d83ae8282810381007e067c04652e638340473d853b053904330c33002f872f802e8224152400240021852101200214970b920b010016 0xd406c80128e34f91a00f934019070036df24e1ae004b4c00f289a304d006db700db6d01b6b4036d5806da769c34d00747a00e8d74d89b004935d1226803616806c2b006d7a00daec0371a806e33006c5e00d8ba052d37509a4814b45d3c6832949f802539004a6a01b4cc0369780252969d24e00949ba6893002522804a420094820129000251d3492360092f401a5d8024b500d96600d2bc01254b490a300494500f2880164f801c9d0039360092640124b80249680d86a01b0cc0321240642080a819009023a59190025a400db4c00f2780124c0025b469635800f2d8012582288aa1c70540096980369f24d92e004a3c00daf401b5d80263d006c76d308d51591980362f006c52d2e6d5a54d98035af006b5d00969c012d34025a6003a4d00b49200e91402d2080fa3d02d47203e8d40b518ca417e9002e51a85aa280b344715e80e2a5a5053a020a6e9413e00f27a01e4f00249ce8b132009263a204c1ca89534612649e0d47181980542480a8410230720460c4025a600793c0092600275bc036b3806c6bd248c603716c025b5804b6a00d6ce012d9803db1807b5b01d6b401ed5c03dab006b4f00d69c01ed0c035a100fa6f00d4d601a99c07d3180ea5b01d4ae03e93c07d21807a3f00747a01e8ec02d1c807a3700746a01e8cc02d1880796f00f2dc0125ac034b38049638fe2c401256c074ad00795700f2ac01e53c03ca700494380c28401e4fc03c9f00793d00f25e0124ac07c9500792700f24c01248c0343581186301d0b603a1680742b01184300f07601e0e403c1980883101f05603e08c03c0d804813d0e2c801653001ca200f93401703003a571650aa00593c00726802e063430aa00593c00726802e063479b2004a38d1c469a1459002ca600394400b27800e4e17b89a00493001907002e060025a63e217cd082c91c4573460a600793cd0024803612806c233dd16e0092da012574024ad00d9560092aba0c55006ca700494dd1427c0124f74489e00492d00725400e4980249280f92401b0b40361580240d00481601b4b8b28950024946861240190500128f006c2500d84600d8d401b19806dad00db5601b6a401ad38035a6814a3dd0e4720528d74291880493d0092740124e40249c68413600926ba0c4d00249880d85a01b0ac0320e406418806c6a00d8cc036d6806dab006b4e00d69a0168f402d1c805a3500b4620124f40249c80493500926203616806c2b00b8390170620128f003635006c6601b6b4036d58035a7006b4d00747a00e8e401d1a803a3100927a0124e80249c804938d0026c0124d407c9a00493101b0b40361580641c80c831 16 65535 7 127 11 2047 23 8388607
def cc_33_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xe90b848e007704dc03700db07603c15ebd2a52a8c2a2068418b5a2c08a062808905d9344c91003f14f813a10d45311026809000090000000 0x6a120e9822003b68c9e6b1678d5002d1c6be2340150d006a160e902a005a3c035095ae011801c17003822d72281ae891002c946b812400d8d401b19801dad59e356b106a401ad38035a6803a3d00b4740168e402d1c6bc23600746baec8d002d1881693dd4027205a4d74789881a85ad6e0ac02e0e405c18806c6a00d8cc036d6806dab006b4e00d69a00e8f402d1c803a3500b4620124f40249c80493500726203616806c2b00b839017062016d2007da2003a4c00949001e9117b92000794cd3e29001e513470a0005a3800746873c11002d1e006c6a00d8cdaccd6b591ab006b4e00d69a00e8f402d1d005a3900b471ac48d801d1a80fa3400b46200e4f74f89c8079355b626206a168e702b00b839017063ab411356922006c6a00d8cdabcd6b571ab006b4e00d69a00e8f402d1c803a3500b4620464f40649c81193501926202a16b5602b00a83d01107200e0c4036bd006d76d8e8d5b151980362f006c5d00769a016d2802da4805b48d8668c00ed175f9a24f127e00b4fb3b89f002d36805a6ad7a4cc0169975b132010a5e00b4bb75897001d27003a4d0074980168f802d1e81694dd3c29205a517468a080592d00b2540124a75a894005926d6824bac04900249081a86a39a0cc02e12405c2080582a015053aac0a002c13005821c948c9aa5170025a400493800f26872811006db6454358d4e698730150025b464a35801b27001e4d0e582a00db7cd3829001e5124d89a006d7a00daedaa11ab53233006c5e00d8ba036df806dbe80db7c8ae6d5a94d9a4e9af6a435d9346b8012d38025a6804b4c01f49a05a92407d22816a4100747a0168e401d1a805a31d3a2940125274d0a469414600f28a01e510024a0e94136d2426a9401a8e403301184902308202a0e405418b4a244009471a888d002ca600394400b27800e4e1ac89a004930 14 16383 6 63 11 2047 23 8388607
def cc_33_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xeca3a43e31b785dd0740dd0032c5ca070c795ba48392023848e021c7811a0407e0df416560d313400ac92a0488822006c71b006c01710017 0xdaf401b5db722356e146600d8bc01b174085bf003b7d0216f800edab701b360935e0076bb81cd7002da7003b4d00b699b6c92801d24ed924800748c00e91401d22003a4100746c00e8d407ca681494901f28a05250401c9e804939dbe26a00e4c52a0351e30660230920461040541c803831007698016d000bd22003b6c00b6c1664d5001d326d82543c40a8042df3041ae005b4c007489b108d0f0822010b6e0076da00ed6b6d1ab010b4e00769a00e8d802d1aec023400727a05a4d40d42d1e0056007cf00379c004e30003b64db06a800e9136b128007a4c6b249000e910025206a214800f28801b5e8036bb6dd46adb88cc01b1780362ee0d37e00b6e4016daacc1b3010b5e00b6a5b6cd3801da6ed934c00768a016d0802da0805b4000b4f400e9d802d356d726600d4bc01694801d23003a450074880168f802d1e81694dd4229205a517480a080593d69626a0164b402494ed512500924206a1a8ef83300b84901708202a0a402c10ed046400b69002a0c3691a6003a3c00b461b3410002db46d03580074d801698001d2a1dc054d98060016d30025a4010b4400f6800524e003c9a003a5c00b4a07c4110f8922006c6a00d8cdb34d6b661ab006b4e00d69a00e93805521003a3d00747200e8d401d1880f93d01927203e4d40649881a92d00724a02a16b6582b00583901506a0220c401c12806d7a00daec0171e801e3b6d346a0078cc00f178036296d136ad9e6cc01ad78035ae803b4e00b69a016d3001d3f5e3272b984d400e99801d2f51025200749c00e93401d1f003a3d00747800e8e761919003a31d7e461b3853401ca480394500928203e4f40a49c80f935029262eec4b401c92a5206a3b60cc00e13801c24803842015083b2810008c1c81183100b69000ed127513e64f264d904b800e93006c946b3124d5e0507441127813e017a6cb3c4a9b1893006c946b21243b40a9ab80a002da64ef27cd784c975c97362126003a3cd6224806a128ec0236c102e035045b089b802d36805a5d00b4b5af895802d2aebb25402149c01693401d1f005a3dd804780164b402c9500592601f24a03e4900d42d1d705600707c00e0c802c15005826 14 16383 6 63 11 2047 23 8388607
def cc_33_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xa93723be050b62a6a08b2895e1ab03454484190609f853e827a0ce051c0036866910d0097c92c8c5318a2114010d6c1a002a2848308820d101028008 0x6c5f00d8ae01a97c0352d806a5700d4a602692c04d2380495f0092b601255c024a980494b00928e0124bc0249580492700924601a16c0342980984b0130940261180541580a82300903601204c036b7806d6700d6de01adac035b3806b630136b6026d5c03537806a6b00d4ce01a98c04d2d809a5701747e02e8ec05d1b80ba3300d2d401a588044ad00893a0112640224a80449100686b00d0d402216c0442d0088570130ac0220fc02c1f00883b0070740220dc01c1b00883300b0640220bc0241700882b00f05402209c03c1300882300904401b17c0362b806a5f00d4b601a95c03529809a4b01348e01a57c034ad80695700d2a602652c04ca380b92f01925604649c05c9180685b00d0ae01a14c0442580984a01308e02611805c1780882b01704e02208c0640f80881b01902e02204c036b6809c6de068d801b17c0362b806b5201369400e9b781136005a61e024c001a97c0352d806a5700d4a602692c04d23f0016ddfe2d80125877f0b000695f00d2b601a55c034a980994b01328e0424bc06c95b5312701b247bf41877e03000685b00d0a602612c04c2500984601505602a08c0540d80a813c8e8c8012d2003ca600d94000daf401b5db7c232e5c46400d8bc01b1740362e009b7e01b6fa036df37c1b2809b5e0136ba026d7372126edd249da248bb1c90401d1e805a3900746a0168c7540a680d949d2e28a0365062b89e804939df426a0124c73e024e7404101507202a0c40362e00db7c0136b8012da006c9c007934013afdbe15b80363d006c7600d8d39891677c1ace5c35800d69c01ad34035a6003a6d00b4d200e99402d30d9f255dc247bb708e76791aec5231dee2da0125a62b0b28049618aa2aba984f406c9ce9513501b26202a1a4054309f4054cf60739c80c402eb6003c5cde84d000e99001d221f3044dde4a9bd0db002db0003a64db04a87c8150f801a003a5c0174a07c41100373c005d6cda08d801ad8001d2e6ee250de42d8036583788301ef044dde4b803e49005c28005a5801f4a9674910f68226ad04400b6d1bb8d92ce1aa003a6cb3c4a80364a3768921ec054dd80500135b22a22e00d96800f2c914c510f5822006e78009ad9a591b003cae00d9503d40880225833d02a0089680138dd971178035b5806b6a00d6cc01ad6c035ace5e3490134de01a9ac03533809a63dea4be00e9777992d805a59de04ae00e95775929805a51b3648b5c88fe8891980996f00d2d601a59c04cb1eea15f00f2ba03656c024acee915700f2aa03654c024a8c5214501b27e0364cdde09780d92b6a224e03648c03435809863dd00b6022167738298088513d208856c0cc860158dc0230c003603604f2d2326e545c00b6900168e001d1a003c543d00a8022120f28226e336c0076b1b88d30f382a005b68cb46b1b688e001d1a1e605400b698012d2003da2010b4002d49000e91003ca6014940 15 32767 6 63 11 2047 23 8388607
def cc_33_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3c27980fc907e401f20078a0f8f6dbc17cd61e444f19137e1db7ced5aca6d8121aa821dbee45cb58d4236a00346159f08b53549629e4ccb18248211d4d8b46c1b7e001b 0x1c7cd70025a600d94800f288012d3003c9e00d9302c22a002250003428008838011291c6c1938d02e006d6e00d8d601b1a803633006b4f00d69c01ad3403537806a6b00d4ce01a98eba927d59249a384874649079611f803a3de544760168e79391b803a35e404660168c4034b780696b00d2ce01a58c06ca780d943e3c27e01e4f406c9d804939e3a26e01e4d406c9980493177e25e0364adaf89380d92300d0d601a18cb98249620432c0083c700ec0441cf1903301106243c0ac7181186701b01b026012db8035b5006b660096c401ed3803da6803a3d00b47200e8d402d1880696200f29a01e5140349e80693600d26a01a4d003c9700d9220110720220c403c0c80d811009ad60135a403db7807b6be2e6d201ed9c03db1807b6100d6be01ad6c035ab806b5300f4de00e9b403d35805a6900f4ce00e99403d31805a6100d4be01a96c0352b806a5301f47e0368ec06d1b80fa3300d2ce01a598034b280495b00d2b401a55c034ab00495300d2a401e4fc03c9f00493b87227401e4dc03c9b00493381826401e4bc03c9700492b01f25401e49c03c9300492301f24401e1ac0443480786300f0c201a16c0342980d83b02306603e0ac07c1180781b00f03201204c08c08806d6900f6dc01ed880352f006a5a00d4ac01294803d1f007a3d01f2d201e58401c9680592900724a01648408c3480786102305204608403eb6806c6d00d8c201e94801cb680596100f2ba03e55408c30806c5b00f4bfc5496f8a12b807a5300d49e01a92c03523806a4300f2be03e56c07cab80795300d29e01a52c034a380694301f25e05a4ac07c938169230230b601e14c0342580684302305604608c07c0d81181300d6be01ad6c035ab806b5300d4be01a96c0352b806a5302947e0368ec06d1bd142330092be0124fc0249d8049370092660124bc0249580492700924601a16c0342980c83b0190660320ac0641180481b00902601b1bc03635806c6700d8c601adbc035b5806b6700d6c602ad3c055a580ab4701568601a9bc03535806a6700d4c602a93c0552580aa4701548602e8fc05d1d80ba3701746601a5a8044a100893201109e02a138044258088470110860221080441f80583e01107600e0e80441b8038360110660160c80441780482e01105601e0a8044138078260110460120880340e806c6e00d8bc01adbc035b5806b6900d6ce01ad8f8c1b0806b5f00d6b601ad5c035a9806a6f0074da01a9ac02d34806a670074ca01a98c02d30806a5f00d4b601a95c03529d7423faae4775188de8991980696f00d2ddc585b7898b600696b0092d201a59c034b280696300d2c4012587890b000695f00d2b601a55c034a9c4913f86e2770884de05099bbe12f72e256d7049d4209180686b00d0d201a18f8883080685b00d0a65c40ecae81990e02b1c004619006c09009809d6b013ad2027178035ad00da6f0074da0369ac02d3480da670074ca03698c02d30809a5f00d4b601a95c04d2980d96f00f2da0365ac024b480d96700f2ca03658c024b080995f00d2b601a55c04ca980d92f01b25603649c06c9180a86b0110d202a18c0443080685b0130a602a0ac0541180a81b01502601f5bc03eb7004d6b009ad401b59c026b3007d6301bac40271bc03633807c5f01b8ba01f15c03e2a80fa6f00d4d601a99c07d31807a5f0074ba01e96c02d2c807a570074aa01e94c02d2880da4b01b48e01e5bc03cb700496b00d2ce01258c06cb100494b01b29401e51c03ca300792f00f25c0124ac03c9380492301b24401a1ac0543180785b00f0b201e14c0442880a84b01b0940361180541580a82300f03601e0640240980a811013ac401b1980462f003a5d00b4b200e95402d2880ba4500f2ba01256403caa804951019292022188044240088220110240275bc036b380bb6f00d6d601ad9c05db180bb5b0176ae0329bc03535806a670194c603296c0652b80ba3f01747602e8dc05d198089620112b40224c8044910088630110c402216c0442d008857e1a0ac0220fc02c1f00883b0070740220dc01c1b00883300b0640220bc0241700882b00f05402209c03c13008823009045c1d5b804e37806c67e1e8aa01adab07137806a6b00d4ce04298c02d2c803a550214976b091e530b780696b00d2ce03658c024acf0e15501b29603651c0849780d92b6b424e03648c0343580a863e180b202a12d2b0251f504601505602a08c0540d80a8130216f9c28d7002da6010a48007488016d3001d1e010a3001508001b5bc036b3806c6a0136b6026d6804dab809b5600d69a01a9bc03535806a6700d4c602696c04d2bf0923f00747a0428ec02d1cf0823700746a0428cc02d1880696f00d2d601a59c034b180995b0132af0104fc03c9e80d93b009273a484dc03c9a80d9330092620424bc06c95b5812701b24601a1ac0343180985b0130b40261580541d8088390150660220c40541580a82301503602a04c036b7806d6700d8d601b18c04e2d806b6f0096dc01adac025b1804b6200f6b6026d6803dab807b5600f69e01ed3803da1bde34200d4de01a9ac03533806a630134b602695c07d2780fa4300f47e00e8f403d1d805a3900f46e00e8d403d19805a3100d2de0125ac034b500696700d2cc01258c024ad80795700f29e01e538024a1c0914200d27e01a4f80349e80792f00925603e4a803c9380792600924601a1ac0343180985b0130b402615808c2180783b00f07201e0cc0441880f82b01f04601e06c02409806d6f00dace01b18c04e2d806b6f00d6d601ad9c035b1809b5b0136ae02ad3c055a1806a6f00d4d601a99c03531809a5b0134ae02a93c0552180ba3f01747602e8dc05d1980696a0112b40225080449900885b0110b402215c04c2b0088430110840220fc02c1f00883b0070740220dc01c1b00883300b0640220bc0241700882b00f05402209c03c1300882300904401a074036b7806d6700d8dc01b18c03631009c5b0138b4027158035ad806b5a00d6ae026d58035a7f0734e00d69a01a9bc03535806a6700d4c602696c04d2bd7324fa2448601a8fc01d1e806a3b00b47201a8dc01d1a806a3300b46201a5bc034b580696700d2c602656c04cabc4814f81028601a4fc0349e80693b00927201a4df8309a806933009262ef44bdcb095b5612750624601a1ac0343180985b0130b4026158ae02180683be0a07201a0cc0341890d02b1bc04618806c08809806c5b00d8ae01b14c0352f806a5b00d4ae01a94c04d27809a4b01348e02690c034af80695b00d2ae01a54c04ca780994b01328e02650c0849780d92b6aa24e03648c0342d80685301309c02612c04c2180984201505602a08c0540d80a8130078be00f16c01e2b803c530076be00ed5c035a7806b470072be00e56c01cab80395300d29e01a52c034a38069430132760264dc01c2d80385300d09601a10c04c1d80983a01306c02a06c05409806c5f00d8ae01697c02d2d805a5700b4a601692c02d2380695f00d2b601a55c034a980994b01328e0164bc02c9580592700b24601a16c0342980984b01309402611802c1580582301503602a04c036b7806d6d009ad60135a4036b3806d6500dac601358403e37807c6d00f8ce0271940362f806c5700f4de00e9b403d35805a6900f4ce00e99403d31805a6100d4be01a96c0352b806a5301349602691c034af80695e0092b601a568034ab8069560092a601a548024a580994a00f28e01e51803c9780792e0092560364a803c9380792600924603648803c3580886900f0c601e1840342d80685301309602612804c2300a82b01504601e06c03c0c80481301502201b17c0362d806c5700d8a601ed7c04dab806b4f00d68e01e57c06cad80d95700f2a601a53c034a580694700d2860264ec04c9b80a85b00f0a601a12c0342180983b0130740260d80540d80a813 17 131071 7 127 11 2047 23 8388607
def cc_33_57 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fd8c07c47816456405833883802c32c02c0242240009000 0xd8cc01b15804db7806b6b00d6ce026d8c04daf809b5b0136b2026d5c04da9e3e351cc66920269bc03535806a670134c602697c01d2e809a5b00b4b202695c01d2a809a5300b4a35d88fead91dd48237a3a4660265bc034b58069670132c602657e2d0ae80995b0092b202655c04caa8099530092a31284fe1d09dc2413781a266f004bdcc095b6112750a24601a1ac04c3180985b0130b202614d2d02897503b2c60664400ac7281186901b026027cb4d7002da672b248007489c988d002da872b34c00b68001694001d2251b24000747802e8c003628005b4ca344a000e8f39291872914c01b281ca01039311e00f9240170600168e007d1a005b48e4a6893f49f39213272325c0074980364a391092721028 12 4095 6 63 11 2047 23 8388607
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_57 (Nat.sub p 1824)) (cc_33_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_33_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_33_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_33_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_33_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_33_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_33_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_33_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_33_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_33_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_33_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_33_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_33_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_33_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_33_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_33_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_33_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_33_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_33_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_33_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_33_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_33_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_33_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_33_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_33_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_33_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_33_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_33_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_33_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_33_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xc5fe5ad738ca3fe56d338ca3be5053394040e328df9323ce42d1390a64e4297390924e420a38ca33e3ed738c93fe324df8c83be341938d05ce320cf88b61e2eda78896de2896f8a257e225b388960e2218400c57e1915786155e1a15b86059002d7f8535ce108ff84237e0ad3b82935e0a0e400b5bdf91b37e26cdf89837e16ddf85b37e160df81877e060002d5f7d135ccad6f7bb59dee5b732b57dce97f7a36cdce96f7896cde218373a57dde97376364dd849376028dce94f7395fdce55f7385bdce14f32b56dcb1736fc6adc4db37134cdbf19b6fb66dbe4d732a3fdab1ab6ac66daad3b6d356daad336c354daa99b6b250daa49732a3bd951ab6934cd94dab68358d94d9b6514dd96d6b65b56d9615b65040cca8df6425cd571ab6324cd5719b6224cd56d1b6026ed820bb6023cd56d135f234d5699b5ba36d6e8d35c244d725035c124d6e15b55a64d564a355925d62d6b58b56d628db55924d58d6b56356d5a91356056d560a332a33d531735246ad4ed3352466d48d9b5235dcca4ff51234d34d274fb64d3e8d34d341d3493b4db4dd364db4d24ccca4ef4a46ad28dab4b358d28d9b4a13ecca4df49463cca4d73f349d1cd9347234cfcd074614ccfc91b4493ed124f33f244d068e743124d068c741936d064d33f164cfc4f340136cfc4d33f018cca4cf3cc6acf319b3d354cf219b3283bcee15b32839cea1733346ace613333466ccc19b33064cdcd6b37356ccc0f335b5acd6d5b33034ccc0b333b5acced5b33024cca0cc00b53c395bb31365c3918f0e36ecbcd972f364c38d8f1fb55cb31932cb64cb2d731fa3fcaed331fa3bca8d932a040c7e8df2923cc98d1328234c989932625cc9849326028c7e8cf24b64c92d731f93fc8ed931f937c7e0ef20064c801732003cc800d320024c7e0cf0e362c699fb1e364c691cb1cd7cc72dc31a37ec6b5bb1ac62c6ad571a35cc388ff15e7ec571cb17d7cc5edc315a7ec595bb16362c564930e233c50d8b14030c384d71306ec380e70ee7ec3b1cb10d7cc42dc30e87ec3d5bb0f362c3a0930e033002d2f0d348c2a93f0aa47c2ed230a94fc2a51f08d62c225770906ec2214400b47be5156f936fc1a8eaf9363c16d570246ec0918f0423ac0918b0235bc08d5f02356be4d66fdc69c02d56fdc68bfed92fdb69bf8d56fe13abf6da2f934bbf15a2fc368be4d1efab6fbead8ef9155be615af905900297ef524ebd44a2f7242bd4496f6133bd4492f502900296ef2b61bca5b6f2861bca18000a57bc6d1ae7463bc2d72f024eb9d16eecb5bbb2d4eee036bb2d46ec95bbb254ee7256bae8dae9c62ba716aea34dba6d6ae724eba118ee8242b9c496e702900294ee4b46b96d72e4a4eb9291ade463b8ed66de26eb7893ae2248b7d18ee124eb7c98adfa6eb7e98adf242b78496de02900292edd47cb5ed3edc45cb5ed2edb34eb5ed26da568b5ed1ed934cb61152d837cb5ed0ebc562b5b5a2bc36fb5516ad5456b319c2cc36db30db2d2b5cb4a4d2cc361b415c2d0b4cb424d2d0350b30d56ce452b3a492ce252b30d52cce70b32d52cc23aaf0d8ecb355afd1baca464afd18ec8c55b2292abf462b1f1c2bf36fb1ad86bf36eb16d72bf363afedb6bfb55b0ed52bfb4dafe8eac2354afe4eabf936afe0eac0028afe0dabf362af0d46be354af6d8ebc15daf21babc05100291eaed6faeb1c6aed67abb1aeb9366abb18eb7e7eadedcaaec5badb156aeb6eabad5ab5256aba98aaea5aaba4d6af56faca1f2af567ac7156af06eabf5baafd62abf1baaf056aba0e400a3fa955bead246ab11c2ac27ca9559eaa45faa915eaa455a949baa9456aa15baa846ea9495aa5125a975bea6470a9759ea50290028ee8fd6fa8f1c28fd67a86d6ea1b57a86d5a8fc62a7f5baa0355a7ed8a8fc5aa3e5369dc5fa7715e8f94ca7117e9c457a3e50297d6fa6a1f297d67a671569786ea615ba98562a5e15a8f841a4117e9606da4115e95455a4017e90057a4b5ba92d62a4a1ba90047a46d5290c5fa4314e90046a3e10000a379535be8a471a361028d346a291c28b96ea2e58a8a27ca2a4928a17095359e54c6ba2119a8834695318e86e7ea1b1ca54c5ba1315684b63a12d2e54b6ea0cd2a83346a0358a81670a04db281354a02d8e54b569cf1b67ed6d9fad8673c659f55f27d4749cf17e7bc6c9ee5c273c579e85ba7a1629cf15673b699ced8e77b569de8da73b619db1c273b5b9d55f2753709ced2e7395b9ce54e54a6e9cb19267d6f9c715a67d6e9c2d2267d639b11b66c34a9b0d266c14a9b051a6c04a9b20e26c04699f58a6ac519aad8667c669a6d5267b639a15ba6856299ed2654a5699517e65457994d6e653539524a2642489891ae6324898918e622629524965745f980d866016095d15e5f13995cd6e5d3569748da5d13995cd4e5bd6e96ed8a5734b9689725a24496694e5724696253a5715b95e53a571539524925556f9571c2555679520a400a3391715645b6f9484ea52136916d8e50c7e9431ca45b5b93ed564bc6e92f18e4d93a9364da4bc6292ed6e4bb5792ed5a45b5992ad8a45b57926d5648468922d5648368916d2e46d6891ada245b479161640095f9108d24413490ad0e4294e90a0640095b904d864106100255e3fa468fe912364638f6d7a3e2428f68d2363638f28d23635b8eadfa3aa348ea4d2363438d85ba361568e24da37c628de98e3614e8da15a3601900254e33a468d2d723394e8ce51a2ec638cad7a2eb638c6dfa2eb438c2d662e96e8ba53a2f06e8ba0640094b8b6d662656e89958a2c35c8a0da6283658a0d5629c5e8a657a283548a295228136898d8e2736e898d462605100251e1e56f87959e1e46b88e4da1e463878dba1e362878d6a1e356882d8e1e16e87858a1e15a87855a1e0390024fe1356f8709f21c17c84d59e1a45f86915e1a45584c5ba194568615ba1846e84c55a13d6f85a1f213d678571561386e8515ba1456284e15a130190024ee07d6f8471c207d6783ed6e0fb5783ed5a07c628375ba0e355836d8a07c5a83117e0c45781e9320ac5f82b15e07a4081e1060845f82115e0804681e100009377855be05a7c8165f1e1567812911e146b80891a0224480ad720214e78518e00a348024d1e136b7fe5b1fe3667fa969fe134784d8de135b7eb5c9fc1647eadf9fb2627ea8d1e13437df155f7b637ded6df82497de559e126e7db5b9e12567ab1b5eac657d31d1eac5f7cf1b1eac577ab155eab697aad8df11367aad85f04707aad6deab597ba4d1eab537aa98deaa5b7aa94deaa4b7ac991eb1247aa8cde116e7a7159e756e79d199e7a6479e951e7263784559e114e7875bde507c78759de44557861b9e256e789589e246e786159e10190024cdcd56f77f1c5cd5677351addcc66772d19dca4e772919cd46376d9f9db47273516dd9b6c766d51d9363734d59d8361751155d4363759189d6356750d65d4c68752da1d434b7349b9d335474ad8dcd2567455bdd1567734939d016e734539ce56f73a5f1ce567734509cd0290024bdb1d6f6c759db1c6b726919c994e726519b1c637228d1b1b4271ed8db1a6e6c6959c5c62716101b1a4670d155c336370f189c33596c65b9b19566c6539bd56f7021f1bd5676ff155bd06e6f75b9bdd626f71b9bd0566c6065b245f6ee1b5b24576c8d6db23536e6491b22326e3155b205f6c815db5d6e6d7589b5c6e6d61b9b20476d2d51b2c5f6cb14db33516cad79b20466c60600092b50f5bdb03486bb1c5af24e6badc143d676b6da143c6f6b2d21abc5e6aed2143c6b6a95f1aa37050f19da936068d199a334a69e959a334869a991a334268c929a524868c529a415468e8c1a314650f18da167e686d21a147250f16da035867b9c99f26e67ad8143c5763d1bd8f46363d16d9b67066c9b19b26063d15d8f25b63c95d98b51662d158f25663c93d94c6e65318994c5a65315994b5a652d598f24e64cd719327c63c92d8f2476469318fb5463e9f19024463e9918f24350ed898bd6e6369218bc636309558c24e62e98943b5a57b5bd894706249f18927057b59d8825557b1b98745c57b1ad5ec636111598434a6105298414657b18982d6e60b1895ec5a6075895ec566031c15ea6f5f71b57dc655f71557db695f6d855ea6e5eedf17ba5c5ee8f15ea6b5e95f17a46057a99d7926c5dcdd1782645dc9917725c57a98d6aa6e5aa9b56aa5d5aa9597426c5aa9557284a5ca1196aa545aa939712545aa935702545aa8f56f2545aa4a96e1545aa4996ca5c5b29516a82a5ac5516b0185aa0995ea6257a96d6856e5a09b96826257a9696745857a95d6456e591589654605911996445e57a9595f46257c9895f16e57c5a960c6c582d415f16657e5515f16257a49943b42576d215c4635731895c34250e9695b25855edbd5a23855ed8d5836e560d895815555e8c94396e55ad2154463557189543425509695415650e5895334854718d52462546d094395a5375894fb5453e8e14db6353ad114e3625368c9439565195bd4bb7052e5f14656752a9814a4555185b948d6e5231b94615651b17d4726051b15d4613c50e52944c625121014394650e0c4009274ed5bd3b5674ed1ad4094e5025193b4634ecd393f1344ec9393d3634f71893d3594ec5b93b1564ec5393b01900248d3984e4e60980085b4c718d3835c4de13931c5b4c615d3535b4d4d4d353514c615932c624cb1693334d4cad693184e4c6098008534c2d712f84e4be1192c4634b05892e3594b01b92c0624b01392c02600212cfbb5f4aad712623f4a6131262374a2d712613f4984dd2735c4980fd260373eed4d253593ee97cfba533ee8fd2326e3ee8ed2046248053120140480131200403ee8dd1db6e4769b91d928476490fba33472d64fb95f3ee54cfb93f46a5b8fb93b45f18917a4c45e9011784c45e100fb9374589b91616e3ee4ccfb92f450061140143ee4ad1334843d18d1224e43cd890fc6243e9b91025443e9890f3423ee49cfb923436d64fb85f432150fb8533ee0fd0b06e3ee0ed0846242093108240420531081403ee0dd0596e4161b90582c416090fb8334104a1041243ee0bd0206e4080b1020243ee0acfb8273fe5b8ff9343fe1b8fb8233f84f0fe1343ee07cfd06e3ee06cfb8173ee04c0084a2ee97ce32453d453cf514b3e0d40f805c3d451cf694c3da050f51433d413cf504738c910f425c3c8d50f22543ca910f224c38c4bcf03543c2910f023c38c4acee3603ba900ee25438c49ce73543b0940ec12c39c8d0eb25439c5b0ea1303a6490e71543a2910e714c39e910e701438c48ce4b54392950e5244392930e302f38e950e30272ee94ce22592ee57ce113e2ee54ce025437ad8cdea6e37a588bb92f3765b8bb92b368d88dba5f36e94cda3503680f0da0302ee49cd9354346d8cd1a6e35e910d72613465b8d445f354d30d523835114cd4253346510d181834a910d2253346050bb923342964bb85f2ee14ccf2442ee0bcce06e2ee0accbb6232ed40cb93c32e4c0bb8273285b8ca06e2ee08cc935431ad8cc825931a5b8c693e31a0c8bb81f316170bb81b310d50c42382f4d8cc313e2f4988c23442fed88bf96e300570c01442fe588bd2322f4188bd86e2f60b0bd03a2ee05cbc0442ee04c008462cb5bcba0462e51c0b907c2cb59cb295a2d917cb64572d9154b604a2ca1b8b54562cf5b8b3c6e2ce120b28562ca0980083b2255bcaf4712c2528af4702bc1f4af07c22559c8946b2b7198894632b19f8ac47222516cab156224588aa16e224568a95652241bca3c5f28f15ca696e29a588a3c5528eda4a3b6328ed84a3b4b28e1288906e22419ca006e280158a145f280150a00242241889e86e27a0908905a26b9f89d45826b9c89c47026b5d89b57026a1f8890572671908a56f2631588a56e25ed208a5632471b491c5525715091b4a246d2491a4a24691893248246528919462461288a562241144903612291988f354228d8c8dd6e2375888a3492321108a06222b17c8b34822b14c8a048224158890260020cc73d6f21f1c473d671cf1ac85466214138850461cf18c82e7e20b1f882c7220a13873c5b1ff5bc80c70202df07fd671fe8d073b421ce8f47395a1f4d847d1621e315478b631ed1887b3561e2d6479c681e6da078b4b1e21287386e1ded5076b631da120738561d35bc754701d359c7384e1ce0980082b0d75bc720441c31c4713691c21f035d671be11035c6b1ba1b06c4661b01386c0461b2d686c0440d718c6867e1aa1906847e1a6110684721a2d706804e0d716c6656f19a1f0665670d6d3835a351925583596218e5b83595a1755bc614701845f06107c17559c604551745b85dd6e1775885e06c1771985d1560d65085c57c14717c51c5716ad8451c55146d8c51b5b16118858356146d6451b531571a055b7c156da051b4b15315451a3e1461285245514ad50520461460c83586e1431903cd6f13d1584f3590f35b83cd631331b44cb491321283cd6212f1843cc6e1259c04936c124d90493540f2d8c3cb5b0f2d4c45d6e11718845b6e116d883cb5110f5b843d6210f1b83ca3e0f21884145f10514c4105e0f21203d56e0f55883d46e0f41b83dc5e0f71483d0440f20c8358560db5bc3b3700db59c39b560e6d3436b620dd5b83736e0dcd883734d0dad683584e0d60980082302b5bc340440cb1c4333690ca1f00ad670c61100ac6b0c21b02e4660b81382e0460bad682e04402b18c2c67e0b21102c47202b16c0aa4e0a55bc29a7c0a61f02956702a9080aa3a02a8d80a95a09a8d00a93202a1bc1ac5f06b15c2436106b1541ab6306ad6c21c62086d581ab5906ad4c1fc6807eda01ab4b06a4f81e16c0771541a93206a4a81a92606a1281b12406a0880a86e02a19c1906e02a1881806e02a16816c5605ad641256e0491b814b64052d501236304d5b81346e0484c81204802a1580cd6f042dc00cd6703cd580f34d032d880d56e034db80d362032d680a84e02c1b80b05402a1080081b0055bc015670051ac0784e01e11801463004938012360045680114200cd8c0446200cd64030320041b8020480041580104e00204c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 fullMask g_33 ep_33 1839 bds_33 (dagTraceF fullMask rootStock 10 f_33) (cur_33 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_52 : treeBlockF 1664 1696 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_53 : treeBlockF 1696 1728 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_54 : treeBlockF 1728 1760 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_55 : treeBlockF 1760 1792 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_56 : treeBlockF 1792 1824 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_57 : treeBlockF 1824 1839 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nj_33_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_27 (fun _ h1 h2 => treeBlockF_at nb_33_28 h1 h2)
theorem nj_33_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_28 (fun _ h1 h2 => treeBlockF_at nb_33_29 h1 h2)
theorem nj_33_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_29 (fun _ h1 h2 => treeBlockF_at nb_33_30 h1 h2)
theorem nj_33_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_30 (fun _ h1 h2 => treeBlockF_at nb_33_31 h1 h2)
theorem nj_33_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_31 (fun _ h1 h2 => treeBlockF_at nb_33_32 h1 h2)
theorem nj_33_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_32 (fun _ h1 h2 => treeBlockF_at nb_33_33 h1 h2)
theorem nj_33_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_33 (fun _ h1 h2 => treeBlockF_at nb_33_34 h1 h2)
theorem nj_33_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_34 (fun _ h1 h2 => treeBlockF_at nb_33_35 h1 h2)
theorem nj_33_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_35 (fun _ h1 h2 => treeBlockF_at nb_33_36 h1 h2)
theorem nj_33_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_36 (fun _ h1 h2 => treeBlockF_at nb_33_37 h1 h2)
theorem nj_33_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_37 (fun _ h1 h2 => treeBlockF_at nb_33_38 h1 h2)
theorem nj_33_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_38 (fun _ h1 h2 => treeBlockF_at nb_33_39 h1 h2)
theorem nj_33_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_39 (fun _ h1 h2 => treeBlockF_at nb_33_40 h1 h2)
theorem nj_33_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_40 (fun _ h1 h2 => treeBlockF_at nb_33_41 h1 h2)
theorem nj_33_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_41 (fun _ h1 h2 => treeBlockF_at nb_33_42 h1 h2)
theorem nj_33_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_42 (fun _ h1 h2 => treeBlockF_at nb_33_43 h1 h2)
theorem nj_33_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_43 (fun _ h1 h2 => treeBlockF_at nb_33_44 h1 h2)
theorem nj_33_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_44 (fun _ h1 h2 => treeBlockF_at nb_33_45 h1 h2)
theorem nj_33_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_45 (fun _ h1 h2 => treeBlockF_at nb_33_46 h1 h2)
theorem nj_33_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_46 (fun _ h1 h2 => treeBlockF_at nb_33_47 h1 h2)
theorem nj_33_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_47 (fun _ h1 h2 => treeBlockF_at nb_33_48 h1 h2)
theorem nj_33_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_48 (fun _ h1 h2 => treeBlockF_at nb_33_49 h1 h2)
theorem nj_33_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_49 (fun _ h1 h2 => treeBlockF_at nb_33_50 h1 h2)
theorem nj_33_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_50 (fun _ h1 h2 => treeBlockF_at nb_33_51 h1 h2)
theorem nj_33_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_51 (fun _ h1 h2 => treeBlockF_at nb_33_52 h1 h2)
theorem nj_33_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_52 (fun _ h1 h2 => treeBlockF_at nb_33_53 h1 h2)
theorem nj_33_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_53 (fun _ h1 h2 => treeBlockF_at nb_33_54 h1 h2)
theorem nj_33_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_54 (fun _ h1 h2 => treeBlockF_at nb_33_55 h1 h2)
theorem nj_33_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_55 (fun _ h1 h2 => treeBlockF_at nb_33_56 h1 h2)
theorem nj_33_57 : ∀ i, 0 ≤ i → i < 1839 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_56 (fun _ h1 h2 => treeBlockF_at nb_33_57 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 1839 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1839 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := nj_33_57
theorem lb_33 : LowerBin fullMask rootStock g_33 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def wg : List Gate := [⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 3940608160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241384 * 2 ^ 32 + 3940608160)) (12 - 1) := by
  rw [show canon fullMask (4008241384 * 2 ^ 32 + 3940608160) = g_33 by decide]
  exact lb_33

end PEqualNP.Outside.L_meta_88213

theorem PEqualNP.Outside.L_meta_88213 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241384 * 2 ^ 32 + 3940608160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 3940608160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88213.table2_from_lowerBin (4008241384 * 2 ^ 32 + 3940608160) 12 PEqualNP.Outside.L_meta_88213.root_lb PEqualNP.Outside.L_meta_88213.wg 17 rfl PEqualNP.Outside.L_meta_88213.wfits PEqualNP.Outside.L_meta_88213.weval
