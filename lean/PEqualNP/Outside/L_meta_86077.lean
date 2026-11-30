import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86077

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

def m_4 : Nat := 0xaa00aa00000000
def s_4 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_4 : Nat := 0x2002a00000000
def ep_4 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xaa00aa00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_6 : Nat := 0xf0f0000
def s_6 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_6 : Nat := 0x1070000
def ep_6 : Nat := 0x60000000000000000000000000000010200000000000001040000
theorem epk_6 : ep_6 = edgePack 0xf0f0000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_8 : Nat := 0xff0000
def s_8 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_8 : Nat := 0x170000
def ep_8 : Nat := 0x6000000000000001200000000000000140000
theorem epk_8 : ep_8 = edgePack 0xff0000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xff000000000000
def s_9 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_9 : Nat := 0x17000000000000
def ep_9 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_9 : ep_9 = edgePack 0xff000000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0x2222222222222222
def s_10 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_10 : Nat := 0x2002200020222
def ep_10 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x2222222222222222 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a
def s_11 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_11 : Nat := 0x2000a0002020a
def ep_11 : Nat := 0x20000000008000002080002000a00020008000000000000000000020000000202000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a0a0a0a0a g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaa00aa00aa00aa
def s_12 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_12 : Nat := 0x2002a000200aa
def ep_12 : Nat := 0x8000000028000000a80000000000000000000200080002000000020020000200000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaa00aa00aa00aa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f000f000f00
def s_13 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_13 : Nat := 0x100050001000700
def ep_13 : Nat := 0x20000000400000006000000000000000000000000000000000001000000010002000100050001000400
theorem epk_13 : ep_13 = edgePack 0xf000f000f000f00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xaaaa0000aaaa
def s_14 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_14 : Nat := 0x2a000002aa
def ep_14 : Nat := 0x28000000000000000000000002a000000a8000000080000020000000020000002000000000000000000
theorem epk_14 : ep_14 = edgePack 0xaaaa0000aaaa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704a2941282314418810861042084108210420748e81d03a0740c901c001 0xf238751a360f1a068b8305ca22a9314488904c44221c080e26852482520108e07460284c1022060f02069ea3fe91df28df7467b13fd49de04deb267512fa495c849df246e03f641db00dd6066982f40159e09cd046601f2c0d8c05c1026000f 11 2047 5 31 10 1023 17 131071
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a2a0a092898881808080808080646060606044404040404040242020202004 0x3f071f034f014760938461c344d1266690320998840bc9e5c4d2d0316014a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_14_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_14_2 (Nat.sub p 64)) (cc_14_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0xf838f834063fec28ec24063b0637e3440633053f053bc64cc640c44cc4400537b13cb134b018b0140533052f052b97489740943c94300527814c814480188014052376387634043f683c6834043b04375d440433524c5244042f444c4444042b042739340423041f041b1e481e401e381e300417084c0844083c08340413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 64 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 64 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) i = true := nj_14_1
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff00
def s_15 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_15 : Nat := 0x150000005700
def ep_15 : Nat := 0x420000000000000000000000000000000000000004000000020000001000000002000000150000005400
theorem epk_15 : ep_15 = edgePack 0xff000000ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_15_2 (Nat.sub p 64)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 64 bds_15 (dagTraceF m_15 s_15 5 f_15) (cur_15 0) s_15 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaaaaaa
def s_16 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_16 : Nat := 0x202aa
def ep_16 : Nat := 0x2a800000000000200a8000000000002020000000000000202000000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaaaaaa00000000
def s_17 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_17 : Nat := 0x2002a00000000
def ep_17 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaaaaaa00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x33333333
def s_18 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_18 : Nat := 0x11131333
def ep_18 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_18 : ep_18 = edgePack 0x33333333 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccc
def s_19 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_19 : Nat := 0x444cc
def ep_19 : Nat := 0x44c80000000000040088000000000004000000000000000000000000000000044400
theorem epk_19 : ep_19 = edgePack 0xcccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccccccc00000000
def s_20 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_20 : Nat := 0x4040c00000000
def ep_20 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_20 : ep_20 = edgePack 0xcccccccc00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f
def s_21 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_21 : Nat := 0x107070f
def ep_21 : Nat := 0x6080000000000060008000000000000000000000000010202000000000001040400
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_5
  · exact lb_6
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_21_1 (Nat.sub p 32)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 43 bds_21 (dagTraceF m_21 s_21 6 f_21) (cur_21 0) s_21 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 43 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f00000000
def s_22 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_22 : Nat := 0x107050f00000000
def ep_22 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff
def s_23 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_23 : Nat := 0x1700ff
def ep_23 : Nat := 0xe80000000000000000000000000006000000000000001200000000000000140000
theorem epk_23 : ep_23 = edgePack 0xff00ff g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00
def s_24 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_24 : Nat := 0x11005700
def ep_24 : Nat := 0x46000000000000000000000000000000020000000000110002000000000011005400
theorem epk_24 : ep_24 = edgePack 0xff00ff00 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00000000
def s_25 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_25 : Nat := 0x17003f00000000
def ep_25 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_25 : ep_25 = edgePack 0xff00ff00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000
def s_26 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_26 : Nat := 0x11170000
def ep_26 : Nat := 0x60000000000000006000000000000111200000000000011140000
theorem epk_26 : ep_26 = edgePack 0xffff0000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff000000000000
def s_27 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_27 : Nat := 0x1117000000000000
def ep_27 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_27 : ep_27 = edgePack 0xffff000000000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_27 : ∀ b ∈ bds_27, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaaaaaaaaaa
def s_28 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_28 : Nat := 0x2002a000202aa
def ep_28 : Nat := 0x28000000028000002a80002002a000200a8000200080002020000020020000202000000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaaaaaaaaaa g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 6, g_14), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_10, s_10, 5, g_10), (m_17, s_17, 5, g_17), (m_4, s_4, 4, g_4), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_11
  · exact lb_12
  · exact lb_16
  · exact lb_10
  · exact lb_17
  · exact lb_4
  · exact lb_1
  · exact lb_0
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c01e63760dd80548944351014404d10ae201a8001 0x1c5d4c5a1c561c551c541b5e1b5d1b4e4b4d4a5982511a4952412a3da2392a3522310959095109490941093d093909350931385d3855384d1845383d583938355831081e08121a541a4438244c5984512b5d4b5a2b562b552a5e2a5d724e1a4a1a4622422a3e4a3d0959095109390931092d09290925092148595851382d682a582958288826382538245821081e08124a542a44382431280924582838241c5e54522b4d1b4a1b461b45425e4a5a4a5622521a4e2a4d1a3e1a3d0949094109390931092d09290925092118495841382d682a582958287826382538245821081e08121b4f4b4b1b4793432a4f4a4b2a4762432a3f1a3b1a371233094f094b09470943093f093b09370933092f092b09270923384f484b38475843383f183b18375833382f282b28275823081f081e081b081708130812001f 14 16383 6 63 11 2047 16 65535
def f_28 : Nat → Nat × Nat := unpackForestF 0x148e45a1bc51749c290ca29125e32504948519801f 4 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 11 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 11 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 11 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 11 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3333333333333333
def s_29 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_29 : Nat := 0x1113113311131333
def ep_29 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000001110110011101000
theorem epk_29 : ep_29 = edgePack 0x3333333333333333 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_29 : ∀ b ∈ bds_29, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xcccccccccccccccc
def s_30 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_30 : Nat := 0x4040c000444cc
def ep_30 : Nat := 0x40c000000408000044c800040008000400880004040c0004000000000000000000000004040000044400
theorem epk_30 : ep_30 = edgePack 0xcccccccccccccccc g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_2, s_2, 4, g_2), (m_20, s_20, 5, g_20)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_2
  · exact lb_20
theorem sub_30 : ∀ b ∈ bds_30, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x12c09604b02581281863c3021030417e13f01f80fc07e03919c80e406e13509a80d406a0350178cbc05e02d080d8001 0xaa400f5ccb50a240c15cb950045c1450a940a354144804440f5c83507a5c7250045c1450613c5934142804243b5833500f482b40043c1430195c11540f4f0f4b0f470f43da4fd24bb2479a430e3f0e3b0e370e33914f894b694751430d3f0d3b0d370d33492f412b21270923044f044b04470443043f043b0c3a043704360433042f042b04270423041f041e041b041704131412001f 13 8191 6 63 10 1023 16 65535
def f_30 : Nat → Nat × Nat := unpackForestF 0xc9e192efa85d5cbaa0191eaa053540c86153c2a5bb5074b8e9402a3ad3c5a68150c297852b2eb05d40ba0052712b82550291801f 5 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 28 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 28 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 28 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 28 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f0f0f0f0f
def s_31 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_31 : Nat := 0x107050f0107070f
def ep_31 : Nat := 0x20000000408000006080006000a00060008000000000000000001020000010202000104050001040400
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0f0f0f0f g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 7, g_21)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_21
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 7 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff00ff00ff
def s_32 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_32 : Nat := 0x17003f001700ff
def ep_32 : Nat := 0xc000000028000000e800000000000000000006000c0006000000120030001200000014000000140000
theorem epk_32 : ep_32 = edgePack 0xff00ff00ff00ff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_23, s_23, 5, g_23), (m_8, s_8, 4, g_8), (m_25, s_25, 5, g_25)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_23
  · exact lb_8
  · exact lb_25
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a080f057413a01c82e40700b11c0e0001 0x383818343828182484580c50623038481844524431245234323463440a5c425429282124382818240b4f0b4b0b470b430a4f0a4b0a470a43a23f923b72371233094f094d094b094729450943293f293b29372933292f292b29272923084f084b08470843183f183b383a183718361833182f182b382a182718261823181f181e181b181718132812001f 13 8191 6 63 11 2047 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0x28fc51dc458146e4d1151a125434684490519801f 4 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 11 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 11 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 11 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 11 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff00ff00ff00
def s_33 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_33 : Nat := 0x1100150011005700
def ep_33 : Nat := 0x420000000400000046000000000000000000000004000000020011001000110002001100150011005400
theorem epk_33 : ep_33 = edgePack 0xff00ff00ff00ff00 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15), (m_13, s_13, 5, g_13), (m_24, s_24, 5, g_24), (m_5, s_5, 4, g_5)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_13
  · exact lb_24
  · exact lb_5
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28d0a3018c023008716181860210283060c08301f465b896c05a05602580160058016005801486520148052013454b08b5e01b0001 0x28441303c029441203c0193404014040481a03c018341902c008240801c02b5c1603c01834018341334e1234200929009210081e008121e45e1d45200a3900a311c15a029560294e0294d02945021420293e039320092e009221b05e1805a170561505202846028450383e1403d1103c0183a018360383501834038320082e0082a00826008220281e0201d02844019340801402b5001a5c0a2500095c09150080500603c018340502c008240401c01934008140f45e0e45200a3900a310295e0d1520294d0214a02946029450193a019360092e009220c05e0b05a07056030520284e0284d0383e0183a01836038320082e0082a00826008220281e0201d9e34f9334b763475334301a4f4e24b01a474824301a3f3923b01a372a2330094f0094b00947009430093f0093b00937009330092f0092b009290092700923009210284f2504b028471f0430283f1003b02837010330282f0182b01827038230081f0081e0081b0081700813008120001f 14 16383 6 63 11 2047 20 1048575
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701d817409d007401d007401d006e19b806e01b8069159c2497924049011054400a1c28009c126048842008020 0x1f8140282405048f0d39d9a100929012420207804094745e8c8a514d680dab01b4e0369a06d1559a14425e824b500959f12901a460348a068f9591e8093901262024b404948092501242060e41c188282d7a0540e0a5d014038260504a0a0901c108081e0102406911991a02834036a0cc94004ae32150050b8c4141791e2e12801248b40a0141200a3405068e1179ba2901b5e6c6a406d3559a501b460368ad4979a12d30256584a4069380d2681a3e5647a024e404988092d012520249404908283d0306a0a0b41c1482825070420207804092923803468a04e0049a0403801472028c414af0295d052aa80548e0a50294603274064d8049700922050ac0a15538271804a4c08c2c1081c1f0183a0306c0e0c804170082a0104c02088140f2001d10080060d00494809210103c020481c1a0081401472028c414aea015a052ac0a55414a70d1420527c0e4c8049700922050bc0a17520271504a4608c0c1081c1f2203d42078060e80c1b03835030680e0c804170082a0104c02088140f2001d 14 16383 6 63 11 2047 19 524287
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9406404900240090022c58b021c487021c082155ac560158051154403570d403404c823104b440d802c209081c2060418006000450004000 0x5f120c425384487000f5e012b84716c8d2d09c0093405068024a404908081e01024108f2b09403924aa05002093622eea45ae28adb915769af6c35dd669da8d363124b72410347ba48eb411ce7238cc46c068d40d1a2c231012b20254404a4809410127b8c4e8049cdd1380126c024d4049a009310125202484e8248e0410507b640eac01cd7038a806c0a0d4141a030310103c02049791c5213801269440e0141a01b5e036ba06d5659a94534a0368c069580d2ad024e824953c919a12101a3e9647a024e404988092d012520249404908283d0306a0a0b41c14828250704202078040933240014680e0901412009290124202078040901b5d966b406d580daa81b4e6c684069780d2ecd24e7c49530919612101a3e9647a024e404988092d0125202494049081839070620a0b6501503829920500e0981412828240704202078040901a447805006d11d8142f23405068bc921991e4312801249080a0141201b5c 14 16383 6 63 11 2047 19 524287
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x982cc026013008c346023010063921c00e007003801810c006002c11600a825402808f147802c40c286003000450200004000000 0x845c0395c801500085c7f0507835c7d25c7c2500095c7b1500285c7834e7234200929009210081e008129145e6b45d9235e6d35d9234e91349713426e3419025e01a5d01a5c4125901a558f2528e2518c2500095e0095d0095c009590095589152009518115000929009217e05e0285d0285c18059028557a05279051770500081e008127535c7425073150720507035c6f15000b5400b4401a3465138009345c0385603400929009210081e008122f23c64128009245b028038246523864234009345a038550345f020 13 8191 6 63 11 2047 20 1048575
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9ea61a41a409869808c68c088288084251a4844423a52e62e02e0226220220147140140140121120120101008000000 0x9845e6c45d9d35a9c359923566c351923469a34501a4da024901a453e24147239382310094d009490094500941009390093100929009210284d9f04902845150411e0390f0310081e00812753447035401a5c332500095c9b1500285c080502f23801a349913800934040380283497028028249503c018349d45e9c45d914556a4529a356913559834e6a34d01a3d9623901a353423100959009510093d00939009350093100929009210283d94039028350b0310081e0081200b5c8d250881507805000b5c871503345c0095c8b1500385c7d0508d35c01a5c0095c8a1508005c7c0508d34e7434200929009210081e008128745c8835c8b25c8a2500095c7f05c7b05083020831208834e87349733426f34186129851218401e82012 12 4095 5 31 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_5 (Nat.sub p 160)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0x4fa499f09202d3e522f4a45d9b2a128d5a649c4a34e97051288e6541e4a03901696eed39dda4bba5e774a4ee94635a73ba508a4b914941dca94134e82693044a60890c101e8324104049dca83f9507f0a0ee179ed2e3da507b2a0ee149dc28bc34e770a002d1dc9ae39250722a0e4141522b37b5c6f2a0a915551af2a35d5469ca8d35511d2a23954470a88d9911c3223454274bc4a57890af01e5f240bc049509c2d2385a468b44e1501d2a03954070aa4a154142a03601686a24e1441c27a4e4f48c0292d252724a464947a920a9241400a433a8bc75148e9ad1d25e42250840a0e92d1d2563f05074948e8151db4e3b684740a0051d95c5e2b8a456d48ad2f15a5a314a062540c42815a562d4785a4a0b41415a522b47a028cca11c141382609c4c11804259004e2008c400f4801e1001d010862317846290895a110bc320f064160885a110ac2c0f044290883d1269c24d08441e0083b028bc0514808a90105e020b41094020a804050020ac080f010160201c020a40407404198001f 8 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 161 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 161 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 161 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := nj_33_5
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffff0000ffff
def s_34 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_34 : Nat := 0x153f000057ff
def ep_34 : Nat := 0x42c000000000000000000000002a000000a80000040c0000020000001030000002000000150000005400
theorem epk_34 : ep_34 = edgePack 0xffff0000ffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 6, g_14)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_34 : ∀ b ∈ bds_34, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 6 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff
def s_35 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_35 : Nat := 0x111757ff
def ep_35 : Nat := 0x46e800000000000600a8000000000006020000000000111202000000000011145400
theorem epk_35 : ep_35 = edgePack 0xffffffff g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 7, g_21), (m_18, s_18, 5, g_18), (m_16, s_16, 5, g_16), (m_19, s_19, 5, g_19), (m_23, s_23, 5, g_23), (m_26, s_26, 5, g_26), (m_24, s_24, 5, g_24), (m_8, s_8, 4, g_8), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_18
  · exact lb_16
  · exact lb_19
  · exact lb_23
  · exact lb_26
  · exact lb_24
  · exact lb_8
  · exact lb_0
  · exact lb_1
  · exact lb_5
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd186c990b5a8b580b501b500b206b200af069c269c009c009c009c009906990099009606802c6c2858285800580058005702570057005406402814d700a80001 0x5b5401b440523800a3402934028342034800b4406a4804a44059481f1440286c160640385c018540284c058481e044028400303c0083402b4f02b4b02b4702b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330294f0294b02947029430493f0693b04937069330092f0092b00927009230284f0284b02847028430583f0583b05837058330082f0082b00827008230581f0481b048170081301b5c03c5000a5c192500495c069501105c1723800a340693804934058380e03405c5e05c5d01b5d03b5901b5503b511b34d1a349183451634100a5d00a5900a5500a5100a4d00a4900a4500a410295d0695902955069510494d0694904945069410092e009220285d0485902855048510584d0584905845058410581d0581500a5c122500495c069501105c048500f23800a340693804934058380e0341434f1334b103470d34300a4f00a4b00a4700a4300a3f00a3b00a3700a330494f0694b04947069430493f0693b04937069330092f0092e0092b0092700923009220584f0484b05847058430583f0583b05837058330082f0082b00827008230581f0581d0481b04817058150081303b4f03b4b03b4703b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330494f0694b04947069430393f0393b03937039330092f0092b00927009230584f0584b05847058430383f0383b03837038330082f0082b00827008230581f0481b048170081301b4f01b4b01b4701b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330494f0694b04947069430193f0193b01937019330092f0092b00927009230584f0584b05847058430183f0183b01837018330082f0082b00827008230581f0481b04817008130aa5c07250052380aa34069380493405838040340934f0834b06347033430aa4f0aa4b0aa470aa430aa3f0aa3b0aa370aa330494f0694b04947069430493f0693b04937069330092f0092b00927069230584f0584b05847058430583f0583b05837058330082f0082b00827048230581f0481b04817008132745f2645b214571d45300b5f00b5b00b5700b5300b4f00b4b00b4700b4304a5f06a5b04a5706a5304a4f06a4b04a4706a4300a3f00a3e00a3b00a3700a3300a320595f0595b05957059530594f0594b05947059430093f0093b00937009330592f0592d0492b0492a0492704926059250585f0285e0585d1c05c0585b0585a0585715056058550c05405853028520584f0384e0584d0b04c0584b0184a0584701846058450a04405843038420083f0083e0583d0203c0083b0083a0083700836008350083400833008320582f0682e0582d0481f0481e0481dc034fbf34bac3479f34300a4f00a4b00a4700a4300a3f00a3b00a3700a339d14f9b14b9a147981439613f9413b921378d1330092f0092b00927009238c04f8a04b7d047770436f03f6d03b6c0376a0330082f0082b00827008236101f5501b29017010130001f 16 65535 7 127 11 2047 20 1048575
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe801c41b8017000e001c0037816f00de01b01b6006c00d703ac075806b00d5039c1e8964f048d227d3cf01190a2814500088310021c0818401830006 0xd470128d2009c3f1340b070f80d0052404a44746b8e4d41b8a6361440d278124d02c0c0681462260bc511789a31244602b8b8550349e049340b0301a05229a7c434b8268ef4d0c252784a4b564941291c252304a430947e128ec251b84a337829eec52dc0a3b51436827ecc4ed909bad1330125e124ac0493809230f09e1612c3c23858430f07e160ec3c1b858330905e120ac2414808270904616084340f8081b0102e0204c252304a450b05216084152f02a520349406918051f00a3901464128c5591804956092aa124b834968482e0d05a160642c08d345fa48b73915e522980b5f016b602d5c05a980b4f0169602d1c05a184a5f054bc1296e312d04a57094ac1294c152904a4f0749c1292c0d2504a470348c1290c1d2100a3f0147c028ec051d00a3901470028dc051b00a3301464128c561180495f092b6a856824ab84956092a61253c24a58494709286024fc049d8093701266124bc24970492d0f0be1616c3c2b858530f09e1612c3c23858430107e020ec041b808330905e120b834168481f0903c1206c240c8481309024160442e2a03b48050d86c1900c2e05858500a8061401c260184412078020d014361a064070b8061501c2605848110880e100401e00834050b8641501c26018440e078940d0882201834058a00ed40052e07250016d890d80253606a60462d816581103601868030c816180142e180540709806110301e00834050b85c1501c26018440a078260d0142e0e0540709806110201600824 15 32767 7 127 11 2047 19 524287
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60da80b500650aca0194032015f0aa434b32d640278a47108e0114121823b107208d4217861f203c047800e02043004080800100020000080000000 0x70b8061501c2604848110880e1001c2601844016d974d80253606a60b80d8061a00c32048600709806110149c02834b469002d10352404a440b29164510142604848b00880a100262f04c5d036ba0ed640daa83b51014ba02964052a80a51092ba0a56424aa829510929a12514049700922050ba16164142a858510b092161042c0e84815be8bf7916eda2bd7453016be02d6c05ab80b530169e02d2c05a380b43094be1296c252b84a530949e1292c252384a430147e028f8051d80a3701466028c82caf8595b0b2ae1654c2ca78594b0b28e1650c049f8093b0126e024cc24978492e0b25a1249c249284923092441217c142f0485b090b41215eb02b04853050a41213c1c270484b030941211c0c230484307084020fc041f0083b01074020dc041b00833010641209c2413048250903e16078240e81a5ca84b0129500d2801a4807480028e2291806958092a9249a0153003a4c11490129101d2000a3888461448e21118009388426002db281b004a6c034d006992793000a3882460268e2011800938802600a480140848158032900e5001498009287c24134d2005a247268054c0069601d2802a4c9849012910152000a387a4601a52024a2058489608806510252248044928b31d144252e84a55092ac125541ca70194a0328c0e508049f0093a0126c024c814970492a0924c0a4883c2e878550d03a0a064340a828110d4901291218ae42150 15 32767 7 127 11 2047 19 524287
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe70669f3727517eaab55455aa2835517558a8243246013100807e04bec09ed12cf4f5d1524b3cd4a25b1e1b648ce186308318018808b4205a002c8113c50092c04000004 0x1c6c03c6004a6c06a608316c0396881164039600295c80154058187f01405c5f05c5e05c5d08b5f01b5d8935b03b5908b5701b558835303b5102b4f08b4b08b4702b4300a5f00a5d00a5b00a5900a5700a5500a5300a5100a4f00a4b00a4700a4300a3f00a3b00a3700a330795f0495d8715b06959079570495586153069510294f0794d8414b0794707945029430793f0893b079377e1330092f0092b00927009230285f0285e0285d0284f0284e0584b058490284302842058417003f0583b0883a0883708836058330082f0082b00827008230781f0581b078170581302b4f02b4b02b4702b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330294f0294b02947029430393f0393b03937039330092f0092b00927009230284f0284b02847008430383f0383b03837038330082f0082b00827008230581f0581b058170581301b4f01b4b01b4701b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330294f0294b02947029430193f0193b01937019330092f0092b00927009230284f0284b0284a0284702846008430183f0183b01837018330082f0082b00827008230581f0581b058170581302b4f02b4b02b4702b4300a4f00a4b00a4702a4308a3f08a3b08a3708a330294f0294b02947029430793f0793b07937079330792f0792b07927079230284f0284b02847008430583f0583b05837058330082f0082b00827058230581f0581b058170581302b4f02b4b02b4702b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330294f0294b02947029430693f0693b06937069330092f0092b00927009230284f0284b02847008430583f0583b05837058330082f0082b00827008230581f0581b058170581302b4f02b4b02b4702b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330294f0294b02947029430493f0493b04937049330092f0092b00927009230284f0284d0284b0284705845008430583f0583b05837058330082f0082b00827008230481f0481b048170481302c5f02c5b02c5702c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4302a5f02a5b02a5702a5307a4f07a4b07a4707a4300a3f00a3b00a3700a330295f0295d0295b0295a0295702956059550594f0594b05947059430093f0093b00937009330592f0592b05927059230285f0285e0285d0284f0384e0284d7c04c0284b0184a0284701846028457b04402843028420083f0083e0283d7a03c0083b0083a0083700836008350083400833008320282f0682e0282d7902c0282b0282a0282704826028257802402823028220281f0581e0281d02b4e02b42018360183501c5e03c5d01b5e03b5d02b4e02b4200a5e00a5901a5200a51762500495d019550185905851018360183503c5e03c5d01b5d03b5901b5503b5103b4903b4100a5d00a5900a5500a510495d0695904955069510185d0285901855028510884d710450183a0183607a5406a4804a440395c019540394c06948731440394000c5003b4001c6c03c6001b6c03b6801b6402b6002b5c713540183401c5f03c5b03c5a01c577545603c5303b5f02b5e03b5b03b5a03b577435603b5302b5203b4f03b4e03b4d00a5f00a5b00a5700a5300a4f00a4b00a4900a4700a4300a4100a3f00a3d00a3b00a3900a3700a3500a3300a310795f7215b07957089530394f0394d0194b0194707945039430393f0393d0393b06939039370493503933039310092f0092b00927009230885f0585b70057058530184b0184a05849018470184603843038410183701836018350082f0082b00827008230781f0581b078170581301b4f01b4b01b4701b4308a4f08a4b08a4708a4300a3f01a3b00a3700a330794f0794b07947079430193f0193b01937019330792f0792b07927079230584f0584b05847058430183f0583d0083b0183701835018330082f0082b00827038230581f0581b058170581301c5f01c5b01c5701c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4307a5f07a5b07a5707a5301a4f01a4b01a4701a4300a3f00a3b00a3700a330595f0595b0595a0595708956059530194f0194e0594d019470194501943019420093f0093b00937009330592f0592b05927059230185f0285e0185b0185a018570885601853018520184701846018450083f0083e0183d6e03c0083b0083a0083700836008350083400833008320182f0682e0182b0182a018270482601823018220181f0381e0181d01c5f01c5e01c5b08c5a01c5701c5601c5302c5201b5f01b5b08b5a01b5701b5601b5301b4f01b4e01b4d00a5f00a5b00a5700a5300a4f00a4d00a4b00a4900a4700a4500a4300a4100a3f00a3b00a3900a3700a3300a310795f0895b07957089530194f0494d0194b01949019470194501943069410193f0793d0193b0193701935019330092f0092b00927009230885f0585b0885a0885708856058530184f0184e0384d0183f0183e0183b018390183301832058310082f0082b00827008230781f0581b078170581303c5e03c5d01b5d03b5901b5503b5103b4903b4100a5d00a5900a5500a5100a4d00a450495d0695904955069510794d079450285d01859028550185105849058410383d0183a018360583501c5f03c5b01c5703c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4307a5f07a5b07a5707a5303a4f01a4b01a4703a4300a3f00a3b00a3700a330595f0595b05957059530394f0394d0194b0194a0194701946059450093f0093b00937009330592f0592b05927059230385f0285e0385b0385a038576b05603853028520384f0384e0384d0083f0083e0083b0083a008370083600833008320382f0682e0382b0382a038270482603823038220181f0181e0181d06a5804a540195c0695807954019500394c0694807944039400185400b6c673600796c0196801964069606606c058600283c6434800b4406a4804a440294c06948079440294005848630446945f6845b654576245300b5f00b5b00b5700b5300b4f00b4b00b4700b4304a5f06a5b06a5a04a5707a5606a5304a4f06a4b04a4706a4300a3f00a3b00a3700a330695f0295e0695b0695a069570795606953029520694f0394e0694b0194a069470194606943039420093f0093e0093b0093a009370093600933009320592f0592e0592d0785f0585b07857058530784f0584b07847058430083f0083b00837008330482b0482a05829048270482605823058210481704816048150185c048586005401850 17 131071 7 127 11 2047 20 1048575
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x81aa9df4f74c61abcf60d45741e53f25429a4752d101a3ab2cd4ac2b144ac00278709e00240706bc91192c3a180532c120503c180c85026180882010240400010000204004080002 0x2b4f02b4b02b4702b4300a4f00a4b00a4702a4308a3f08a3b08a3708a330094f0294b0294a0294702946029430493f0493b04937049330492f0092b00927009230284f0284b02847028430783f0783b07837078330782f0782b07827078230481f0481b048170481302c5f02c5e02c5d02b5f02b5b02b5702b5302b4f01b4d02b4b03b4902b4701b4502b4302b4100a5f00a5b00a5700a5300a4f00a4d00a4b02a4a00a499e24800a4700a4600a4500a4400a4300a4100a3f00a3b00a3700a330295b0295a04959029570295602953029510294702946049450493f0493b04937049330092f0092b00927009230285f0285d0285b0285707855028530284f0284d0284b05849028470784502843028410783f0783b07837078330082f0082b00827008230481f0481b048170481304a5d04a550295e0495a04956029520394e0194a01946039420093e0093a00936009320292e0492a04926029220785a850560682e068220681e0681d02c5f08c5b08c5702c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4302a5f02a5e04a5d04a5704a5502a5302a5204a4f06a4b06a4a04a4708a4606a4300a3f00a3e00a3b00a3700a3300a320495704956049550694f0394e0694b0194a069470194606943039420093f0093e0093b0093a009370093600933009320292f0292e0292d0285f0785b84057028537204f0784b08847078430083f0083b00837008330682f0682d0482b048272a025068230681f0681d0681b05819068179c015068130581104c5f04c5e06c5d04b5f01b5d04b5b03b5904b5701b5504b5303b5102b4f08b4b08b4702b4300a5f00a5d00a5b00a5900a5700a5500a5300a5100a4f00a4b00a4700a4300a3f00a3b00a3700a330295f0295e0295d0294f0294e0494b049490294302942049410493f0493b0893a0493704936049330092f0092e0092b0092700923009220485f0785d0485b04859048570485504853058510284f0784d0784b0784707845028430783f0783b07837078330082f0082b00827008230481f0781d0481b04817048150481302a5d02a5a02a5604a550295e0295a02956029520394e0194a01946039420093e0093a00936009320692e0492a04926069220285e028520784a088460083a008360682e068220281e0281d02c5f02c5b02c5702c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4302a5f02a5d02a5b02a5a02a5702a5604a5504a4f06a4b04a4706a4300a3f00a3b00a3700a330295f0295e0295d0294f0394e0294b0194a029470194602943029420093f0093e0093b0093a009370093600933009320292f0692e0292d0285f0285b02857028530884f0784b08847078430083f0083b00837008330682f0482b04827068230281f0281d0281b058190281799015028130281103c5e03c5d01b5d03b5901b5503b5103b4903b4100a5d00a5900a5500a510195d0295901955029510494d049450193a019360785d0585907855058510383d0783501c5f03c5b01c5703c5303b5f02b5e03b5b03b5a03b579735603b5302b5203b4f03b4e03b4d00a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3d00a3b00a3900a3700a3500a3300a310495f0495b04957049530194b0194a04949019470194603943039410193701936019350092f0092b00927009230785f0785b07857078530384f0384d0184b0184707845038430383f0383d0383b05839038370783503833038310082f0082b00827008230481f0481b048170481306a5a07a5604a4d01a450295e0895a08956029520194e0194a01946019420093e0093a00936009320392e0492a04926039220184a018460682e068220181e0181d01c5f01c5b01c5701c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4304a5f06a5b06a5a04a5708a5606a5301a4f01a4e04a4d01a4701a4501a4301a4200a3f00a3b00a3700a330195f0295e0195b0195a019570895601953019520194701946019450093f0093e0093b0093a009370093600933009320192f0392e0192d0885f0785b08857078530184f0184b01847018430083f0083b00837008330682f0482b04827068230181f0181d0181b058190181795015018130181101b4f01b4b01b4701b4308a4f08a4b08a4708a4300a3f01a3b00a3700a330494f0494b0894a0494704946049430193f0193b00937019330392f0092b00927009230784f0784b07847078430183f0783d0183b0183701835018330782f0782b07827078230481f0481b048170481301c5f01c5e01c5b08c5a01c5701c5601c5302c5201b5f01b5b01b5701b5301b4f01b4e01b4d00a5f00a5b00a5700a5300a4f00a4e00a4d00a4c00a4b00a4900a4700a4500a4301a4200a419324000a3f00a3b00a3700a330495f0495b0895a0495704956049530194f0194e0394d0193f0193e0193b019390193301932049310092f0092b00927009230785f0785b07857078530184f0784d0184b01849018470184501843058410183f0783d0183b0183701835018330082f0082b00827008230481f0481b048170481303c5e03c5d01b5d03b5901b5503b5103b4903b4100a5d00a5900a5500a5100a4d00a450295d01959029550195106949069410193a019369105d0585981055058510884d8004503a4d04a450295e8f15a81156029520394e0194a01946039420093e0093a00936009320192e0492a04926019220785a7f0560384e038420083a008360682e068220381e0381d01c5f03c5b01c5703c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4304a5f06a5b04a5706a5303a4f03a4d01a4b01a4a01a4701a4604a4500a3f00a3b00a3700a330395f0295e0395b0395a039579015603953029520394f0394e0394d0093f0093e0093b0093a009370093600933009320192f0192e0192d0885f0785b7e057078530384f0184b01847038430083f0083b00837008330682f0482b04827068230381f0381d0381b05819038178e015038130381102c5f02c5e02c5d02b5f02b5b02b5702b5302b4f01b4d02b4b03b4902b4701b4502b4302b4100a5f00a5b00a5700a5300a4f00a4d00a4b00a4900a4700a4500a4300a4100a3f00a3b00a3700a330295f0295d0295b0295707955029530294f0294d0294b06949029470494502943029410793f0893b07937089330092f0092b00927009230285b0285a058590285702856028530285102847028468b0450883f0583b08837058330082f0082b00827008230781f0581b078170581300c5e00c5d01b5d03b5901b5503b5100a5d00a5900a5500a510495d0695904955069510294d079450285e0285d0284e0084902842028410583a0883602c5f08c5b08c5702c5300b5f00b5b00b5700b5300b4f00b4b00b4700b4302a5f07a5b07a5702a5307a4f07a4b07a4707a4300a3f00a3b00a3700a330295f0295e0595d059570595502953029520594f0594b0594a0594708946059430093f0093b00937009330592f0592b0592705923058578b056058550584f0384e0584b0184a058470184605843038420083f0083e0083b0083a008370083600833008320582f0682e0582b0482a058270482605823058220281f0281e0281d08c6c03c6001b64713540883403c6808c6401b6c08844018380283407a6c06a6004964079548501406a6807a6407a540496c0295c05954069500085004a6c06a600496c06968049640596004954058188501403b5000a5c822500195003c5003b400695002850 18 262143 7 127 11 2047 20 1048575
def cc_35_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe00fe00fd81fd01fd00fd00fc81f907f900f802f800f800f702f700f700f406de2cd218aacf96a882a86ea85aa847a64780478047804486448041862bac0057 0xbb120b9014b9124bb2340295c039540394c01944ba018b80140084c01844b413cb31300285c038540384c01844b102cb002401b4f01b4e01b4b00b4701b4302b4200a4f03a4b00a4700a4300a3f01a3b00a3700a330294f0894b08947029430193f0193b0193701933be12fbd12bbc127b71230284f0884b08847028430183f7603d0183b018370183501833b602fb502bb2027af0236701f5d01b500172401303c5d02c5903c5502c5101b5d01b5901b5501b5100a5d00a5900a5500a510495d06959049550695101856018550884a088460183a018366601e2301201c5f01c5e03c5d01b5f01b5e01b5d01b4f01b4e01b4b01b4901b4302b4201b4100a5f00a5e00a5d00a5c00a5b00a5900a5700a5500a5301a5200a51ae25000a4f00a4b00a4700a4300a3f00a3b00a3700a330195f0495d0195b01959019570195501953069510294f0894b08947029430193f0193b01937019330092f0092b00927009230185fad05d0185b01859018570185501853058510284f0884b08847028430183f7503d0183b0183701835018330082f0082b00827008236501f5b01b4e0172101301b4f02b4b01b4700b4300a4f00a4b00a4701a4300a3f00a3b00a3703a330294f0294b02947029430393f0193b01937039330992f0992b09927099230284f0284b02847028430383f0183b01837038330982f0982b09827098236401f5a01b4d0172001301b4f02b4b01b4700b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330294f0294b02947019430393f0193b01937039330092f0092b00927009230284f0284b02847028430383f0183b01837038330082f0082b00827008230681f0681b068170681301b4f02b4b01b4700b4301a4f02a4b02a4702a4303a3f01a3b01a3703a330094f0094b00947009430093f0093b00937009330092f0092b00927009230284f0284b02847028430383f0183b01837038330482f0482b04827048230081f0081b008170081301b4f02b4b01b4700b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330294f0294b02947029430393f0193b01937039330092f0092b00927009230284f0284b02847018430383f0183b01837038330082f0082b00827008230581f0581b058170581302c5a02c5601b5e02b5a02b5601b5203b4e01b4a01b4603b4200a4900a4100a3d00a3900a3500a310493d0693904935069310285e0285a02856028520384e0184a01846038420283e0283d0082e0082a00826008226301e5901a4b0161f0124835801b5001b4803b400093ca41300285c0e0540384c01844a202c0082401b4f02b4b02b4a01b4702b4600b4301a4f02a4b02a4702a4303a3f01a3b01a3703a330094f0094b00947009430093f0093b009390093700933009310092f0092b00927009230284f0284b02847028430383f0183b0183703833a602fa502ba3027a10230081f0081b008170081301c5f01c5d02c5b02c5a01c5702c5601c5501b5f01b5e01b5d02b4f03b4e02b4d00a5f00a5b00a5700a5300a4f00a4b00a4900a4700a4300a4100a3f00a3d00a3b02a3a00a39ab23800a3700a3600a3500a3400a3300a310295f0295b02957029530394f0194b01947039430293f0293d0293b0293a06939aa138029370293604935a913402933029310092f0092b00927009230285f0285b02857028530384f0184b01847038430283f0283d0283b0283a05839a80380283702836a7035a003402833028310082f0082b00827008236201f5701b4a0171d013 16 65535 7 127 11 2047 20 1048575
def cc_35_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x12c692e5804b 0x2c5e02c5a02c5602c5202b5a01b5601b4d01b4901b4501b4100a4d00a4900a4500a4100a3900a310494d0694904945069410285e028520184e0184d0183a0183601c5f02c5e01c5d01b5b02b5a01b5901b5701b5601b5301b5101b4701b4601b4500a5f00a5b00a5700a5300a4f00a4d00a4b00a4900a4700a4500a4300a4100a3f00a3b00a3900a3700a3300a310295f0295b02957029530194f0194d0194b06949019470494501943019410193f0193b01937019330092f0092b00927009230285f0285b02857028530184f0184d0184b0584901847c104501843018410183f0183b01837018330082f0082b00827008236901f5f01b530172701301c5f02c5e01c5d01c5701c5502c5302c5201b5701b5601b5502b4f02b4e02b4d00a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3d00a3b00a3900a3700a3500a3300a310295f0895b08957029530394f0194b01947039430393f0393d0393b06939039370493503933039310092f0092b00927009230285f0885b08857028530384f0384d0184b0184708845038430383f0383d0383b05839038370883503833038310082f0082b00827008236801f5e01b5201726013 15 32767 7 127 11 2047 20 1048575
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_6 (Nat.sub p 192)) (cc_35_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_35_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x3042280b4f016975e4bebc95d7927b846970062e4925c014af2475e0bebc15d993cb32615e09ec01658024af0475a942b42e80b47a0471404e2809a50038a006b420be8415d2130a104f440b28411d0034016873c92004a7ce015012960251e640a80943976ac024fe540a8093b93480024de442ec71568f2b51c05404998084f8b0ac0212df9adbf3537e2b6fc54e140a3f14b7f2d904941fcb23f9547f028fc4cc0423bc04c78088f00f1e0163c02401086ec941c22b3835673288e056dc5aa380570107edc0f0041d808376b0ac020cd8a2fb145b666c0cc1b18a2bb1b4863088c514c040fb0054568bead16d71b02e06c568aeb0d2160a22c044568a6ac158040daa2582a8be5516d451c27b604f4c05515d2da425a484b0885514d1e2ca4044478a254968b5a796b4b422b884540b5a39f1383e2687c0d0b5a19694f2d29672d70e5a816947362986c510b4a19693f2d2765a4dcb9221715c2f2685c550b499952302b46054568040b94054028be0516c941a11360222d8441b00a2b8f3481e2883c1100a298105c1669a2cd2465280b345174702cd04082b06b4f0d69622940442e06b470e4701c0d035a18105402098041100da781b4b074a006d1c111c0203403686040f004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 194 bds_35 (dagTraceF m_35 s_35 8 f_35) (cur_35 0) s_35 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 128 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_4 : treeBlockF 128 160 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_5 : treeBlockF 160 192 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_6 : treeBlockF 192 194 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nj_35_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_3 (fun _ h1 h2 => treeBlockF_at nb_35_4 h1 h2)
theorem nj_35_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_4 (fun _ h1 h2 => treeBlockF_at nb_35_5 h1 h2)
theorem nj_35_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_5 (fun _ h1 h2 => treeBlockF_at nb_35_6 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 194 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := nj_35_6
theorem lb_35 : LowerBin m_35 s_35 g_35 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffffffff00000000
def s_36 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_36 : Nat := 0x1117153f00000000
def ep_36 : Nat := 0x428000000000006002a000000000006040c0000000011121030000000001114150000000000
theorem epk_36 : ep_36 = edgePack 0xffffffff00000000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_25, s_25, 5, g_25), (m_27, s_27, 5, g_27), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_20
  · exact lb_22
  · exact lb_25
  · exact lb_27
  · exact lb_4
  · exact lb_3
  · exact lb_7
  · exact lb_9
theorem sub_36 : ∀ b ∈ bds_36, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x3300b8528188861a20680131c4c013004c01204450ca5c01a0001 0x1c5e0c5d0b5e0b5d0b4e1b490b420b412a5d6a592a556a51395d595939555951d05d4859305548511c590c510b5e0b5d2b550b526b4a2b460a562a551a4e6a4a6a461a420a3e0a3d392d592939255921782d4829782548210c5e0c525a5a3a561a4e1a4d3a451a42095e595a5956095219463945693e293a29366932192e192d881d4819881548110b5e0b526b4a2b465a5a3a561a4e1a423a3d2a3a2a362a35095e595a59560952194e694a69461942293e393d292e292d2839483138294821781d4819781548114c5e0c5d835d1b5933551b512a5d7a592a557a51395d595939555951094d3945085e085d084e484908420841483a2036782e4822381a38162a5c5250395c41500b500b401a500c5e645a34560c524b4e1b4d2a4d6a492a456a411a3d2a35394d894939458941485a2056184e184d183e483918321831282a2826881e48120b4f1b4bc3470b430a4fb24b2a470a431a3f6a3b2a371a33094f594b39470943193fa13b39371933392f292b29279123084f484b70470843183f483b10371833782f282b28274823881f381b38174813001f 14 16383 6 63 11 2047 16 65535
def f_36 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 14 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36 : treeBlockF 0 14 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 14 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 14 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := fun _ h1 h2 => treeBlockF_at nb_36 h1 h2
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0x6666666666666666
def s_37 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_37 : Nat := 0x6042600064666
def ep_37 : Nat := 0x424000000420000046600006002200060020000604040006020000000000000000000000000000000000
theorem epk_37 : ep_37 = edgePack 0x6666666666666666 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_10
  · exact lb_0
theorem sub_37 : ∀ b ∈ bds_37, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40700b801a86d406907481a01d006803383981c8164031838c0c606207101706b805c02d836c0b605b02d816c0ac2ada40d8001 0x1f6800f13c003ac044d402169010340074a80380f01a4b000c2c054160240c011098070240441a01c0d0122880805c0022a01e0f00d0680602c0241600c170008a80284c010220060b05269e0074b003a389ed0c4c49e0064b0032389290c4847e23a3b1111b87c8cc3d29e0054b0eca480151c3a2861c9410d49f8664ec2b26e14933094978464ac1b24e0c9230602780112c0088e0b8430581f8280ec1306e05833028178100ac0704e010230060f8030780183b45b4f003a5801d1e846873da4f0032580191e714873323f9651dc968de144670694f002a5c0252400a8ef8943748a0b7c4fdab276bf13759c99a964bd322567a12735c9180313c0089600447006218030fcd007600c37304198030bcb605600c272881180307c8803c3981b0060b8aa04c010240001f 13 8191 6 63 10 1023 21 2097151
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1aa2a820a7c5785c16158124481114411040500400e238086200711c06118024080110401000400 0x2192e00a54842510449200143f024788b806111a1252d2464e47c688c8049e809357825c024b40c170182d014b0dc93951212423a3a46c024b804968182e0305ab84d1c1ae00b546e2a0d80d1a12c2f1485e480b8530062c3245062498c090168ac2c04c544a078491412e00a544e2b09809121281f140 10 1023 4 15 11 2047 19 524287
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d80d41d40d40d40c44c40b832a4280280202200200182180180102100100082080080080080002000000000000000 0xba0c2d85c01152d04cb2112b95c01550041403967925103578055a015580d520353b894a0351b7942034fb713a034db6132034b80d2d034b2b12a034980d2503178045a011580c52d413b484aca11b0842be0faf03ab80dac032030b80c2d0307ab01da81229844a24e281349c5226944960a250248c5322940 12 4095 6 63 10 1023 18 262143
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8407e37e07e07e07e07457407406e366431b2e12a22811e51a21a01241201011001001000e10a20a00a00a0024020001 0x1f82e004546b038f6170022a3d04c79088ba071d82e004546003803524f0a080c1e0183a039661d2880d2e01a5a03495589100c5e860bb0a170022d00456018aa0115006294204e80094fe119f4213e03e78074ee0d9d41900c260184a03079580eba01c01a782a4b1ac0a33834702b80155030963304468028124b1800a3695c00aa8064b1740a3583867098d010198183205c008a8c60f1881a30028 12 4095 5 31 10 1023 19 524287
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00500280140094346123010c386043021810c07c2be01f00ec37603b01d80ec06c2b6006d22c212105102801400a0050000a000 0x9e25c00a549d1289c124018289b0243c12e0192d0082e0082d9835c00b542c03400c58954509424c932403604c9025c00a541c02400b588d3508c3488b3402603c01b4f00b4b00b4701b4301a4f00a4b00a4701a43a123fa023b9f2379a2330194f0094b019490094701943991419713f9613b92137911338f12f8e12b8a127891230184f0084b00847018430183f0183b01837018330182f0182b01827018230181f7401e0181d018243c01c008545701c00949009410181e570128305c008548203c810346801c 13 8191 6 63 11 2047 20 1048575
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01b00b00b00ac2a82a80a0469c6806426216205a45a05a05625605605605605604c54c04444403c438201c000000000 0x54838bb0b801150241000c1c00cb17094006163002001cb38094402ad00556bf29403518069f00d3d01a6b464c8069737122018bc01168022b00c52be09d7a12af0235d0420186c030d6e4173c02ab704cbc088060f5181da70596a090022a59149a728203079b4095785c008a958170022a5582caa0495207002ac539500304003070032c52a5001858ba080062a0041401cb368944069ed193a01a6c034d4069736122018bd66176c42e0045a008ac03154022a00c52b009d5c12ab423540420187c030f698173a82aa404cb0088060f5181d 12 4095 5 31 10 1023 19 524287
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05f00e84e61e60e41e40b1ab00ae1ae0aa2aa0a246bc6a06626226206205285205205204a44a04244203e203e020001 0x7095c00aa9c04b37c0c00c14dd4b801951801400c2400a6801493cda779342f14b3e09476d1eeca3aee46dd68d7a8af0055a00aadcc54b94a77214ae228dbc50b709f6d93dda25db24b624170c8220183bb0064060aac011a90502a080060e00658d24a0030b1ac1000e59d64a20357806a900d4e01a9a0351708a15f93a01a6c034b9c49100c5e008b401158062900c460188baa0faf41d6a036ae065a60ba001568826690440307b080ee382ccf048011530c0e66149c72839612802236183a0186c03079c00900558c72a018080060e00658c54a0030b1a0106185c008280396739288055a00aac0353708a500d4601a8a034b9bc9100c5ecd0bb94170022d00456018aa01150062900c4e0189b920fae81d64036a80658c0b9f41562026610440307b080ed4814 12 4095 5 31 10 1023 19 524287
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xec5ec0ec0ec0ec0d85d80d80d80c842a82802412012002001c11c01c0142140140140140044040040040001000000000 0xf5880b50803487fb402ea3c7eb587e3507db487d34000c3c7b9497b14100c1e00c129735e0075a96359007580075695b529535194b509334e92b4a90b49903488e3468db428bb418ab4089a5e88a528123e6d23d86959849518394a829468213e6e13d8212e8112977122759217f03e00c3d00c3c3c03900c357c8327c0317a8304501e0d812719340d0307793c76b407613c7494c741447381800c1471a40 12 4095 6 63 10 1023 20 1048575
def cc_37_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0a1a6298260982068016a581425012248120480d5340c12c4561404110031084200080000000 0x18b11f4508c1a6478930030991d040840a4418492348b119450819a6460931fe098fa0408a1a7448d0a1e2930b1418189cbb44c610255161264580f0800480149114230005ac448d02208b10f450870a6006131ee0801f0200f008431162168a10a14c00c263d81003a04108340831200024f2066800093c 10 1023 4 15 11 2047 21 2097151
def cc_37_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9629609609608c58c08a18a07e67e07e07a243c4204204203853802e52e02451c41c01c0125120120120120085004000 0x13f04800c224f0d70016a8e01389d81c0060d23c49800b58969a8460d22446800183c2e8184d0170010a94a34ea41a151c9668c4a34424aa11235048fa8047b022356c9194f8578012b4009569e8a94e853a72295381469b8a14d84da0426b3512e6c896a380b8460440181d9980c806054bc0232d45c989a44c0d125e090018449222c4691425a4980184c7e82048d162328a000a4c808263f010001252009214680f08804a506b800b54911a649c0e0030692445891a2848893200098fb040880a4c305051803c21012 12 4095 5 31 11 2047 21 2097151
def cc_37_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046023010458204102080f05702350da80d40641b201900c805c22e0158626210088003041800a085001840c00408104002000 0xaea5c0065471a3cae02800c24aca5c0065483124ac02800c2485134a803800c341382087134a783800c34aa25ca9a5400c24a8149a794100c1e00c12a695c00d543012cb335eb2b52b225eb1a5db125c0065a00656b0a5500654afa52af24eada4aad246aba429aa3e6da3dab159aa951a093aa0139821366d931821269b12500c2da902aa8829a7028a602600c2500c243a8214781e128128f134a2a48a4a3412030a2b4070124a1a407792476134 13 8191 6 63 10 1023 20 1048575
def cc_37_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xee6ec0e81e41e01e00dc1d81d80d41d40c83c80c02c00c00b04ac1ac0a81a80a41a403da3813413402831840c30c0003 0x1a745e0062d695164018b000c56d222968d147448a18c34eb51a6e7c93b3c49b9d24cad924c709173448599241cb92064c5671e2a38e14eb70a6e384fb1827378132b9898d084aa0a24d8804e00c268061310009201845c1821608106fe0809201e158094884d2ea6a82a030bc8a65d8922ec68177340ba92c5d0532e409001844b79ae002d50d607001834004a2488d00012497d349be1a0dec966f44a36d24db49255e091ae648b7115e004ad00255ae02a56e14eb68a6db04fa6e2756b1366f0995a84bad225a9102e14811006076d003201815308088029500146800a54aa01453409001292009414800f0a0049ba4b95302800c12374972c005001824 12 4095 6 63 11 2047 21 2097151
def cc_37_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0304c0300a9a82a0208801e274567581605811540500388e0380e02549024090240451004010004 0xcb0a4e485052803c31012ce22c66d1431a6991e24cc48266101028627106124ca8a4e445071a27377131a18956604992603c30012bb1200bc0805c0219635cca9a85d4903282b80185cc08280b4083246b991350c80ae006173000a000a4cc69a0002530038b18b450341a66285331228187458c3228614933084800184cc08a4e005040303c01812 10 1023 4 15 11 2047 21 2097151
def cc_37_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x95049064811c28c0c6022831018804402104f067803c01b8ad816c03601a0461c3001800c004c52600e147002450a20500280005 0x3a26bdd035de79ae002d68016adce355005aa730d4b5c69d6d34d9311ef2c8e79446b57231e48acf2054770295b7149c70a35b45071c26db313500c1ef140eb88073c1038df81b0060d4030687d0314b80f0d404a3026945248de11a0d00c2f226974144da80c006050018b1a64508f12638c9000309868040d912e002951c0251b102800c12460d235a0b800854de9a4eecd07744b3b9251dc1276dc9371848b69242a211d41c8db6c2bc0095a004ab6d054b6628d8c145d809f4e44eb5e26ce4132d70975a44b52c05c3302200c0eeb00640302a69011d322e6a892352489a804800c22698d73424b99c25000c2e61c140016b9a025ccd92862c1730c0a00093900498a5407864025a1458d022838c9331409985040 13 8191 6 63 11 2047 21 2097151
def cc_37_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0ce027013419a04d026813409a048164011c13d49e00d865c428194008864402200e0c508280140070c3801c00e00310180003 0xef93cee13cec95cec154eb93ceb01800c1400c3cf834ff7b4bf7347f4343e424fdca4bc7a47bd243aaa3fa323b84a3778233f314ff194bf0147ef143ee93fed93bed137ea9330052f0052e0052d00c4f6b04b00c476704300c3f6003b00c375a03300c2f4c82e4382b00c27390231c82200c1fea01b00c17e981300754e3838e003400549005414c01e1c012b7b5ce303800c34b7b5ce683800c34c8144e184800c44ca144e104800c441b820e3b5ce335400c34e1949e114100c1e00c12e025c00e5435a3c 13 8191 6 63 10 1023 20 1048575
def cc_37_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x841400a000f04780390dc80d836c03601986c816208d906803401a00d006803401a00d0038c1c00a105002800830400200004000 0xef924698513b84b0dd154eb91c4b44d3f807001834004aa7e8160030a96f35cfc01c0060d34c8a1f624cfa9203749725a6a1ff45d0062c803157fc8a3fd35d005ac802d57f66a3f925d0052d002964014b000a560052a80257bf22bbf714eda0a57d051ae0285f313e9e89d7c84d9cc2640092e00496806174010b20085500c288060b8740440181d00c0c80605403023ed238f611a7ac4e3d4269e903800c1a79c12003089e513cf200c006053c46b9e1350 13 8191 6 63 11 2047 21 2097151
def cc_37_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x94025008f163c08f022c48b022c08b021855ca97005c017005c016825610edb3b00ec03b00ec03908e403900e403900cc62f1012b0400004 0x8809721f2548784a21d124006092041497a45061a01e10004a1815c006550a912c85c06216014928d7a493528e4d363734a91cd1a4534591097a4325d90497000a5a00295a402550029523b2528e893a3924d8e08fa3723d80c565e81516ec5257c1415204e4f213155c4b63412a8cc4a62e1288ac49a28125884490de1210060b61c02a86c0a61902885409801825006090a80212680783e0127e917001844002525fa14100607800812003179f945d809171a734d84cd2612345730d052e24d8449261024557c9040095a002564009567e4544009460025140184d83c1280184983812001846006114018440061040181e0f404a0a25c824942072388188d0009388144d2040380060d00092e0024b40182e0f008a0c34f82cd2e0834780cd0dc924f6e892d932475ec90d5623f51c8ed0d2373c48cc0094f00252c0094700250c0093f0024f40093b0024dc009350024cc0092f8084b80092d00613c0184b00611c018430060fc0183b0060dc018330060bc0182e0060ac0182700608c3b02200207c0081b00205c008137949616f15480016001854 14 16383 6 63 11 2047 22 4194303
def cc_37_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc330cc2e5b82d1b42c1b02c09d5f87c1f07c1f06d1b06c165581602b0a0280a0280a02800a00000 0x47e9723e2511e9248f01400309000c88006348d92e46a951062490f02885c1240e961ed4a0005587aca813a0b04204000c1c10008464526312831801e8bc0945a5722c2a87012c8740c42c05000cb115250489201c68c2062b0f61506f0a42924e001859148202700e0820422749d13242894a4c48505bc2728b13152494b304862303d11012 10 1023 4 15 10 1023 21 2097151
def cc_37_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60b60b60ac5ac079a7807807807047006e16c16c06c06065c25c05822982422022001e11e01c11c01251200a4005000 0xa58974941182480060b25c020994d3a6434d948d163734298c97800a5a00295a6125298091a5224597c8fa3723d82c565ef1516f45257d14156c4b65e12996c494e41210060b65a029006094ae02128007847012960522571449581200184400293000a4c94517000c548285625004800611046010824960450209341700085495517800c5a00315a54452948d3a3834d94c93a3a24d94c8fa5223991c8ca45231820565ee15193c535391494705164e141006134bd0490061164c04127c07844012002952271240028d2261249209324624c002952361288b449220028860092421497ac5049e01e10c04a3f25c8d44a22c12487c0a001824 12 4095 5 31 11 2047 22 4194303
def cc_37_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x84121007f157e05d097405c055c557014c452054804e10ba02e00b022c00ac12b00ac02b00ac026149800a70241080420008001820600006 0x770940009580024d04e020003160dd4500061327d04013404000c5e9e91768335d002d565534da00d267f3459b8d0400a5a00296400a569e894400a460029166d23e9288c8009597f45452e14d9f85267c1454f45056612d44c4940185d0021540184d006124018450061040181e13004800a5400609000a4075c940009580024f00181c12c04000a584b49400182c9d808001824002525fc1419cc0784b0129e8d7400b5a002d5800b559b0d3a4934200297a7a25d9e493a6124a9e091a3b2420028f800a3d002565fb1515944f51113557c4b6771299d4494e61210060b67402a0060a6720280060980182500609001821006078490129c01200184400291000b589a8d411e23c0060f2690309bcd7800b5a002d5a6e35297cd3a3934d9b497a6c25299492a6424994c91a3924194c8da60235830565f01514984f66b1399a04d5371315284a4f31210060f6670390060d4ba031284078480129208d2462449880a0018248fc97000a543804a1061242a40a001824 14 16383 6 63 11 2047 22 4194303
def cc_37_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1601b005412a014049e0cf0248ca60500a8014009434a020144301430a00500088001 0x23f25c79494000958006070540100031616f4500061329004000611000949800504cb04d0021168d01e15004800c5ea2917400b5a002d6400b56a28d4400b46002d168325d0029565524da4c92692245984904009597fc545a714da445268f1456d05040185d0021540184da3812801849a3012001846006114018440061040181e14804800b5477c9400095814408000b58698d400183ca180c050010a2917400c5a00315800c55002d7a8a35d002d3800b4d9b88f689239a208d63b231002565fe1517304f687139a144d5701310060f4018390060d4018310060784f0128fd152823580061128245c8fcd72810380060d000a5c 13 8191 6 63 11 2047 22 4194303
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_20 (Nat.sub p 640)) (cc_37_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_37_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_37_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_37_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_37_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_37_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_37_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_37_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_37_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_37_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_37_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_37_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_37_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_37_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0xa3124d189168c29348040a30a2d1812a8d03d46048005a7d0ad768547342a35a149cd0c0c28526a00b439f1aed03172810713e3499f1a2cf85267d0813e14500527ce49767249d392469c894cec0827224b3902a9cc0f4e40a0014873804899daf4ced4a674bd33a5299c9ccd2d42690613393599c1c8028fe5a69d2d34d9692f4c40a25a4a52d2469691f4b44a65c4a12e02096892cb40a4014772b148958a24ac1224c8bd264529311f4988e6508b928048930a6c985064d0b9260410051bc2ad7a156a52424c855a348c9321568b0aa5e8552ec84526154b90aa558f12e4784a23c2491e0288552942a93a1549b0aa3e8551ec6a972354a90a92a85494c5e5262f2831781e8bc0942a4a22c2b91615485493452942290410a9258892744490a22293111418880f44404a152490ea5c8752a43a4a21d2490a82a85414c3407a150510b15c8580c42c0521504c00a33839a4c1cd160e493072458382541c1200129f0134f809a5c12972094a1013478111c4088d20426902038809a1c044b801293000587ca2ebe5145f26bafe0387c9a8bf4161f22bafc0387c8a73ea931f5480f91467c89f3e44d801286e9b4f74da5ba6d1de9470f4a347a49c3d24d1e9070e9b4379c243a653de4278f201874ca5bc2d71e16a0e994777c9e3a650dd327eee13c74c9dba64ddd62b8eb1547589e3ac061d3266e981b74c09802505bf6bcdfb5d6fdae37ed55cd070dfb526fd1cb7e8d5bf2b2df951719ae38cd51bf074df839708a4b84505bf070e025c6fc1b0024fdac692de2346b1a0b58965ac4a2d624e6b126b58579b5030d61526b0a3362971b1050d613e6b09b3584b9ad0b8d60190049db50921a8488d40485fe2f34cd717f8b2bfc525fe28aff141a08b0d04505fd272fe9357f498cdc5866e282fe9097f482cc1265fd20328d71946a0ca15c5fcacb20d71906a0c815c5fca8afe4f98d680bf9396262831253189280bf84e6122c30914184498c22405fc212fe10580292c01415fc200024dd68692b43415a12cad094579298b42465d1a02ecd01744b0ba14c5a122ae4121682bcb41525bdae2d05396829ab413e5a09b2d04b96825ab401900499a98d794c6a4a625e5312ea989714c4aab0028531292989395c4b8ae02853125298919584b8ac028531212985654c2a2a9a5c54d2a2980a94c052a794953ca0a980a14d2b8a602600497a66d394946899b424cd2ca669454568099a4a50d202669193347c99a3d4fc24266579332a49db5c4ec1c26653933294999464cca12664d93325c9a05c4cc0c8024ad2f69097b444bc241ead792d4987ab593d5a91ead44f56a093b5c49c1c1ead38f56949145848a28244930f56927ab484762823a9311d0807ab463d5a1231161188a08c24c3d5a0a2c498f56808a2303d52f224d00f54a48745843a2821c530f52b28545842a28214530f52a2843403d4a520c900f528c7a92e40da01ea4a4ff6a07fb483fda01ea0f8fa6b07d3503e9a41f4d00f50647a8313d8a49ec504f506000927361a71b0d08d84b26c2513bc9e1b08d8ec6807613c3611a9b0578e72987394439c0c1b0548d829c6c14a38d201b0518df2b86f92c37c0c1b0508dd4b86c13e3609e9b04b8d825a6c019004919a2944d107c68836344171a4940d104c0083b33c12184944c20ba6594932c25184170c207c6103631ca81840b8c54a06102630c2e184074010665ba512dca516e138b70945b8462ec2e16e108b705c5c2502dc130020acb504851a5128c2e964524a30b85184e2bc2e146128a308c5485c2a416152090a90385184229ca81460b8a54a05182628c0e80208c8947e44a3b2251b9369709b2504d92426c121128cc892824c35c2249f9124ec938a049a4c24d201124dc892664825c224979124ac8b6a045b4822da011249c892460081e1d1288e8174740b83a04e2042e1020f0810683a04a1d0230fc170740843a03e1e42e0f2130790883a03a1d01b0ec170740643a01c0040d8ac944562943815c158a10ac4e86d2b82b1321ac1c0ac138560943304019c260cc0c05608c3105c1881e0c40d056084300281581f0ac0e85d0602b0361642e0b2130590882b03215cae0ac074010262984814c22004d3c5027028134009a189a5204d2880124f12814094090024860123f0091d88a53045280012370fd2e07e4a03f2481f8280fc120048cc0229e1e12e008a480450c022821b35c0d8a806c0d00227e1a2580089d8591402c498162400b92005c5302c2b01604c0089b854940022661325c098ac04c0900225e1225000895838d401c6900e340079a003c4f01c2a00e03c00893834960022460104f008218040fc150580103b0081b818510110680605c0301e01c0d00c0680602c008198040bc090580102b00813806170030980184400c1600408c010240001f 10 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 660 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 128 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 128 160 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 160 192 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 192 224 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_7 : treeBlockF 224 256 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_8 : treeBlockF 256 288 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_9 : treeBlockF 288 320 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_10 : treeBlockF 320 352 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_11 : treeBlockF 352 384 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_12 : treeBlockF 384 416 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_13 : treeBlockF 416 448 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_14 : treeBlockF 448 480 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_15 : treeBlockF 480 512 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_16 : treeBlockF 512 544 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_17 : treeBlockF 544 576 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_18 : treeBlockF 576 608 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_19 : treeBlockF 608 640 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_20 : treeBlockF 640 660 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nj_37_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_6 (fun _ h1 h2 => treeBlockF_at nb_37_7 h1 h2)
theorem nj_37_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_7 (fun _ h1 h2 => treeBlockF_at nb_37_8 h1 h2)
theorem nj_37_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_8 (fun _ h1 h2 => treeBlockF_at nb_37_9 h1 h2)
theorem nj_37_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_9 (fun _ h1 h2 => treeBlockF_at nb_37_10 h1 h2)
theorem nj_37_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_10 (fun _ h1 h2 => treeBlockF_at nb_37_11 h1 h2)
theorem nj_37_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_11 (fun _ h1 h2 => treeBlockF_at nb_37_12 h1 h2)
theorem nj_37_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_12 (fun _ h1 h2 => treeBlockF_at nb_37_13 h1 h2)
theorem nj_37_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_13 (fun _ h1 h2 => treeBlockF_at nb_37_14 h1 h2)
theorem nj_37_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_14 (fun _ h1 h2 => treeBlockF_at nb_37_15 h1 h2)
theorem nj_37_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_15 (fun _ h1 h2 => treeBlockF_at nb_37_16 h1 h2)
theorem nj_37_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_16 (fun _ h1 h2 => treeBlockF_at nb_37_17 h1 h2)
theorem nj_37_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_17 (fun _ h1 h2 => treeBlockF_at nb_37_18 h1 h2)
theorem nj_37_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_18 (fun _ h1 h2 => treeBlockF_at nb_37_19 h1 h2)
theorem nj_37_20 : ∀ i, 0 ≤ i → i < 660 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_19 (fun _ h1 h2 => treeBlockF_at nb_37_20 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 660 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 660 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := nj_37_20
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xa5a5a5a5a5a5a5a5
def s_38 : List Nat := [0x505050505050505, 0x2121212121212121, 0xa500a500a500a5, 0xa5a50000a5a5, 0xa5a5a5a5]
def g_38 : Nat := 0x1050525010505a5
def ep_38 : Nat := 0x8000000420000004a000040020000400a0000000000000000001000020010000000000000000000000
theorem epk_38 : ep_38 = edgePack 0xa5a5a5a5a5a5a5a5 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_38 : KnownBin bds_38 := by intro b hb; simp [bds_38] at hb
theorem sub_38 : ∀ b ∈ bds_38, 0xa5a5a5a5a5a5a5a5 &&& b.1 = b.1 := by intro b hb; simp [bds_38] at hb
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_38] at hb
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa205102881401a004f067811c88c0c506203100880410e0030007e0bf01f80fc07e03e05f00f807c03e01e04f00780312c0e0001 0xe3481a2883e12878230e83a1b06c320b860110b01e0203a1e110580e0182c0225826170482a078440f088141101822028341009a1c1283423060450b088120e8201b0382e0404406078080ee734fcb69794d1f0da1df24fbd4977491edd21d9a3fb2477568de9119cf94f9e2973651e60a1ca13f93277184de1499c012f7b256ee49dd491ba04f73096dc129b423ae0465a086b20fd581da683a4c06e840d8fc199f02f3505c660acc81397823220444207c5c0f0a81b1402e2204c04090001f 13 8191 6 63 10 1023 19 524287
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8461080600802007c5f078568545414c5304c1033c4f0384e0380e0380d1340d0340d00ac1104001 0x24061e818e5a46e113c295d946e89d704db425d212dd80cb0046d089a01c941e484f310b98054b4225a1128089704db0255611aa08b48449c1d4c0da505d202d8c0f080482041002c 10 1023 4 15 10 1023 17 131071
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42f287a10805f17c1f070db1685a0681a0681a0680fb384e0380e0308c0300b12c0a10a02004401 0x7b40bc0c3634eb6d375a4d909175239ce8c5e149cc507213dc44d4f849c2106f83dba0d6d81ca00d23944b0172b854821120844aa136a04aa611a9045a211280368e0d6782e4e08a701e1204a38389450248408c512204496d2a43468e8fa023d744e629313a0e6183182112001c 10 1023 4 15 10 1023 18 262143
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x88220881e4781e0745a368173585515415054150360c1300b1284a02808218860144500c81204001 0xfe573f154fa063e014f2113b120f40f3c030ec8d0c01c080439044d85539046d8116a03ae20db802e5808b781e1c04b604882d120a4cd24934024c69116944ca0d16b40c64c2f1441e1130134 10 1023 4 15 10 1023 18 262143
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdad8d1bbb8b8aaa8a1a092828080808080805650505050505026202020200400 0x1f01c0e0100f0449d05c9c0505d0449a018990149704496038950341d01c0901092458914509024c8f2408e04c8d0408b15c8a1548913c8813487018860148425c832548202881024 8 255 3 7 11 2047 20 1048575
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdeae8e1cbc8c8bab8b1b0a29290909090909066606060606060363029282805 0xc2148c114464054c0048bf0443c02c2c0202d044bc05cbb05062044b9028b8024b6044b5038b40343a02c27020b1458b0450af14cae140ad04cac040aa25ca9254a8128a7124a6028a502460034a3248a22445f054a1048a0044 8 255 3 7 11 2047 20 1048575
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x909082797863525049484140400f08010000 0x340246784441088d4153341c66034540b090151a42234044c9471908d31c9c63134670a98a0e3101a32844 8 255 3 7 10 1023 19 524287
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_6 (Nat.sub p 192)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x67848cf08802d3f301c660340169602d1f111c62234c4271884d3101c62034016877e522fca25f848bf0880293c0525dd85cbb0a00291ee0145c024014876c112d01c5a0340147e028eeb22c56450ac29958502b026560400146f4a972952a52928a52494a0a2941200a33a0491409128024500440129e0252e702e4e0500128f32062640a00943970892a0e2541a0093f012771b162362846a4c8d4811a132342000937862b90c552189e43134860310c0500499c0a5c814a9020a204120092f7c2b8f8551f00c3e01401256f00f1e4223c0300124eec8d004918084f01096de119bc1b3782e6f03c021280423aeb4e5d49aba8e5a092340245d462ba505941a2e93d63260ba4d57420b01345d07abc0c1741a808465b0380210c041fab85c570a8020ed3826a704a4e08c9c1153822270364e05c9c078041d008374369492501242021b464347c8c5110c98a204443062020d904222001c01066020bcf40c1b14a3628c6c4e8e5a41b136370886c06404171a01c010560209cc02e180540104646134b4221184a2308c461148c221404423074460d88c171182d2303c02088040f9002c1809430118601d0e3481806c3451060170c0220103c2c070040d80817120b82415004098104d0f088041280823010450208814110081d010360205c0a110141a010220203c0407404090001f 8 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 209 bds_38 (dagTraceF m_38 s_38 6 f_38) (cur_38 0) s_38 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 209 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := nj_38_6
theorem lb_38 : LowerBin m_38 s_38 g_38 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def g_39 : Nat := 0x1117153f111757ff
def ep_39 : Nat := 0x42c000000428000046e80006002a000600a80006040c0006020011121030111202001114150011145400
theorem epk_39 : ep_39 = edgePack fullMask g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_35, s_35, 9, g_35), (m_31, s_31, 8, g_31), (m_28, s_28, 8, g_28), (m_33, s_33, 8, g_33), (m_30, s_30, 7, g_30), (m_34, s_34, 7, g_34), (m_32, s_32, 7, g_32), (m_36, s_36, 8, g_36), (m_29, s_29, 6, g_29), (m_14, s_14, 6, g_14), (m_15, s_15, 6, g_15), (m_37, s_37, 8, g_37), (m_26, s_26, 5, g_26), (m_8, s_8, 4, g_8), (m_10, s_10, 5, g_10), (m_38, s_38, 7, g_38), (m_6, s_6, 4, g_6), (m_4, s_4, 4, g_4), (m_2, s_2, 4, g_2), (m_11, s_11, 5, g_11), (m_3, s_3, 4, g_3), (m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18), (m_7, s_7, 4, g_7)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_35
  · exact lb_31
  · exact lb_28
  · exact lb_33
  · exact lb_30
  · exact lb_34
  · exact lb_32
  · exact lb_36
  · exact lb_29
  · exact lb_14
  · exact lb_15
  · exact lb_37
  · exact lb_26
  · exact lb_8
  · exact lb_10
  · exact lb_38
  · exact lb_6
  · exact lb_4
  · exact lb_2
  · exact lb_11
  · exact lb_3
  · exact lb_13
  · exact lb_18
  · exact lb_7
theorem sub_39 : ∀ b ∈ bds_39, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb71b2c926aa10a726c9c40a602297c0a590c9189a45028fc323e818f8063c838ee0a3b018cc420f48755d1b540601a96d264e5a12a1e3d5a8bf6c22da0742e0f5b81fbb002f80001 0x2d6f04d6b08d6702d6301c6f01c6b2146a01c6701c6601c6301c5f01c5e01c5d01c5701c5501c5304c5202b6f02b6e08b6b0bb6a0eb6714b6602b6302b6201b5701b5601b5501b4f01b4e04b4d02a6f03a6b1426702a6304a5f03a5b08a5703a5301a4f01a4b01a4701a4308a3f06a3d03a3b03a3912a3706a3503a3303a310296f0996b05967029630495f0895b05957049530194f0194b01947019430593f0593d1093b0c9390593705935089330c9310392f0a92b05927039230286f0786b07867028630485f0785d0785b0785707855048530184f0184b01847018430783f0783d0783b0783a07839078380783712836078351f03407833078310382f0782b07827038230081f0081e0081d04d6e02d6d02c6d01c6901c6501c6104c5902c5101b6d01b6901b6501b6101b5901b5104b4a01b4606a6d03a6906a6503a6102a5d0f2550596d0996905965099610786d0786907865078610285d078550484d078450783d018350081e0081d02c5f04c5b04c5702c5301b5f01b5b01b5701b5301b4f01b4b01b4700b4302a5f03a5b0da5702a5304a4f03a4b04a4703a4301a3f01a3b01a3701a330295f0c95b0c957029530194f0194b04947019430193f0193b01937019330392f0c92b0c927039230285f0785b07857028530484f0484d0484b0484707845048430183f0783d0183b0183701835018330382f0782b07827038230081f0081d0481b00817008150081302d6f04d6b04d6702d6301c6f01c6b01c6701c6301c5f01c5d01c5b04c5a01c5701c5601c5502b6f02b6e04b6b04b6a04b671d36602b6302b6201b5f01b5e01b5d01b4f01b4e04b4d02a6f03a6b0e26702a6304a5f03a5b04a5703a5301a4f01a4b01a4701a4304a3f04a3d03a3b03a3904a3706a3503a3303a310296f0996b05967029630495f0495b04957049530194f0194b01947019430493f0493d0493b0493a0c9391c1380493704936059350593404933049310392f0a92b05927039230286f0786b07867028630485f0485d0485b0485707855048530184f0784d0184b0184701845018430483f0483d0483b07839048370783504833048310382f0782b07827038230081f0081e0081d0c9380593402d6e02d6a02d6602d6202c6a02c6606c5606c5501b5d1a35901b5508b5108b491334102a5d03a5902a5502a5103a4d03a450595d09959059550895108949099410785d07859078550785107849078410081e0081d06a4c07a3c02b5a01b5601b4e1234201a3906a310393d019350183909831008290082102c6a01c6601c5e1145201b6e02b6a01b6601b6204b5e08b5a08b5604b5201b4e06b4d03a4d01a4502a3d01a3901a3501a3101949099410593d09939059350993101849078410783d0783a0783907838180360783517034078310081e0081d0586c1086008d7c04d7012b7c06b7806b7408b7006a3c03a300597c1097007838150340d9380d82806b440d938120440595c0c95003d601357c04d7001c7c114701037c04b7806b7404b7002b6c0f36403a3806a340597c109700d9380593402c5f02c5b02c5702c5301b5f02b5b01b5702b5301b4f10b4b01b4710b4302a5f02a5b00a5702a5303a4f03a4b03a4703a4303a3f06a3e01a3b01a3703a3303a320295f0295d0295b0295703955029530c94f0c94b0c9470c9430c93f0193b019370c9330392f0392d0292b0292702925029230285f0285d0285b0285707855028530784f0784b07847078430783f0183b01837078330382f0382d0382b0382706825038230081f0081d0681b00817008150081302d6f03d6e02d6d06c6f1946d06c6b04c6906c6706c6506c6304c6102c5f02c5b02c5702c5301b6f01b6d06b6b06b6901b6701b6506b631636101b5f02b5b01b5702b5301b4f1434b01b470e34302a6f02a6e02a6d02a5f02a5e02a5b03a5902a5302a5202a5103a4f03a4b03a4a03a4706a4603a4303a3f06a3e01a3b01a3703a3303a320596f0696e0596d0596c0696b0696905967059650696306962099610d1600295f0295d0295b0295705955029530594f0994b05947099430593f0193b01937099330392f0392d0392b0392705925039230686f0786d0686b06869068670686506863078610285f0285d0285b0285707855028530784f0784b07847078430783f0183b01837078330382f0382d0382b0382706825038230081f0081e0081d02c5f04c5b04c5702c5301b5f10b5b01b5702b5301b4f04b4b01b4704b4302a5f03a5b03a5702a5300a4f03a4b03a4703a4303a3f01a3b01a3703a330295f0c95b0c957029530394f0394b04947039430c93f0193b019370c9330392f0392b03927039230285f0785b07857028530484f0484d0484b0484707845048430783f0183b01837078330382f0382b03827038230081f0081d0481b00817008150081302d6f04d6b04d6702d6302c6f02c6e04c6b04c6a04c6711c6602c6302c6203c5f03c5e03c5d01b6f11b6b01b6702b6301b5f04b5b01b5704b5301b4f01b4d04b4b14b4901b4701b4504b4304b4102a6f03a6b03a6702a6303a5b03a5a03a5903a5704a5603a5303a5103a4704a4603a4503a3f01a3b01a3703a330296f0996b05967029630495f0495b04957049530494f0494d0494b0494a0a9490b1480494704946059450594404943049410593f0193b019370a9330392f0392b03927039230286f0786b07867028630485f0485d0485b0485707855048530484f0484d0484b07849048470784504843048410783f0183b01837078330382f0382b03827038230081f0081e0081d01c6e02c6208c5a01c5602b6e0fb6a11b6602b6201b5e03b5a01b5601b5201b4e06b4d03a6a06a6603a4d01a4503a3d01a3901a3501a31019490a9410593d0a939059350a9310785d078550784d018450783d0783907835078310081e0081d02d6f02d6e06d6b11d6a06d6706d6602d6302d6202c6f04c6b08c6702c6303c5f03c5e03c5d01b6f11b6b01b6702b6301b5f01b5d06b5b06b5901b5701b5506b530935101b4f08b4b01b4704b4302a6f03a6b03a6a03a6706a6602a6303a5f04a5e03a5d03a4f04a4e03a4b03a4903a4303a4203a4103a3f01a3b01a3703a330296f0996b05967029630595f0595d0695b069590595705955069530a9510494f0894b05947049430593f0193b019370a9330392f0392b03927039230286f0786b07867028630685f0785d0685b06859068570685506853078510484f0784d0784b0784707845048430783f0183b01837078330382f0382b03827038230081f0081e0081d02d6e0bd6a08d6602d6206c5e06c5d01b5d01b5901b5501b5101b4901b4103a6a06a6601a5d01a5901a5503a5103a4d03a450595d08959059550a9510785d0785907855078510081e0081d02d6f11d6b11d6702d6301c6f01c6b01c6701c6301c5f01c5b01c5701c5302b6f02b6e06b6b06b6a06b6711b6602b6302b6206b5f04b5e06b5b06b5a06b570735606b5304b5201b4f01b4e03b4d02a6f03a6b03a6a03a6706a6602a6303a5f03a5b03a5703a5301a4b01a4a01a4901a4701a4601a4303a4101a3701a3601a350296f0996b05967029630595f0a95b059570a9530194f0194b01947019430593f0593d0693b0a939059370593506933069310392f0392b069290392703923039210286f0786b07867028630785f0785b07857078530184f0784d0184b0184701845018430683f0683d0683b07839068370783506833068310382f0382b03827038230081f0081e0081d02d6f04d6b08d6702d6301c6f09c6b01c6702c6301c5f08c5b01c5704c5302b6f03b6b09b6702b6304b5f03b5b08b5703b530ab4f01b4b01b4703b4302a6f05a6b09a6a05a6705a6602a6304a5f04a5e05a5d05a5705a5504a5304a5205a4f01a4b01a4a01a4701a4605a4303a3f03a3e05a3b05a3703a3303a320296f0296e0896b0996a099670996602963029620595705956059550c94f1094e0194b0194a0194701946089430c9420393f0393e0893b0693a0a9370693603933039320492f0492e0492d0286f0786b07867028630485f0785d0085b0785707855048530784f0184b01847078430383f0783b07837038330082f0082e0082d0081f0081d0481b048190081700815008130081102d6f04d6b04d6702d6301c6f09c6b01c6702c6301c5f04c5b01c5704c5302b6f03b6b09b6702b6304b5f03b5b04b5703b530ab4f01b4b01b4703b4302a6f05a6b05a6702a6304a5f04a5d04a5b04a5a04a5704a5605a5505a4f05a4e01a4b01a4705a430ca4203a3f05a3b05a3703a330296f0296e0496b0496a049670996602963029620495f0495e0495d0494f1094e0194b0194a019470194604943049420393f0393e0493b0493a049370693603933039320492f0592e0492d0286f0786b07867028630485f0485d0485b0485707855008530784f0184b01847078430383f0783b07837038330082f0082e0082d0081f0081d0481b078190081700815008130081102d6e09d6a08d6602d6209c6a08c6608c5e08c5d01b5d01b5901b5501b5101b4901b4106a5d03a5906a5503a510aa4d08a450996a059660495e0495d01959019550195201951019500494e0594904942059410c9400193a019360392e039220785d01859018550185107849078410081e0081d02d6f09d6b09d6702d6301c6f01c6b01c6701c6301c5f01c5b01c5701c5302b6f03b6b09b6702b630ab5f03b5b0ab5703b5301b4f01b4b01b4901b4701b4303b4102a6f05a6b09a6a05a6705a6602a6305a5f05a5e05a5b05a5705a530ca5201a4f05a4d01a4b01a4a01a4701a4601a4503a3f03a3e05a3b05a3703a3303a320296f0296e0996b0996a099670996602963029620c95f0495e0c95b0c95a0c957031560c953049520194f0194e0594d0393f0393e0a93b0693a0a9370693603933039320192f0192e0192d0286f0786b07867028630785f0785b07857078530184f0784d0184b0184701845008430383f0783b07837038330082f0082e0082d0081f0081d0181b018190081700815008130081102c5f2645b2445702c5301b5f2235b01b5702b5301b4f1e34b01b471b34302a5f03a5b0c25702a530a24f03a4b0824703a430623f01a3b01a3703a330295f0995b05957029530594f0514b05947041430593f0193b01937021330392f0a92b05927039230285f0785b07857028530784f0784b07847078430783f0183b01837078330382f0782b07827038230081f0081e0081d02c5ffa45bf145702c5301b5fee35b01b5702b5301b4fe834b01b47dd34302a5f03a5bc425702a53bd24f03a4bb424703a43aa23f01a3b01a3703a330295fa715b93157029539114f8b14b89147801437e13f0193b019375a1330392f4e12b27127039230085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813010120003f 18 262143 7 127 11 2047 20 1048575
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf001bbe02ef407b409ed003b301ec00faa06ca6070524c10070301c0806de24b700ab923ae402b801ae002ac0caa80a872391509d4715b9994a2439198c81c181a0461a108100042 0x201b608b647e4b8128f03c1400824018b812920252001c6c0b8d0071902e303d458788a0129b0452c39250744b8029103c2400844096d8e4d91c12e08a3c1b2500e49016b789d6b13ace0b58c0e3781c6e038d6271a80e3381c66038c60b1880e2f81c5e038b7111680e2b81c56038a70d14815b783b6b076d40ed9c35b302b63076be0ed6c1dab83b530369e0ed340da581b490368e06d140da183b41054de0a9b84d3589a6a134ce26998153182a62824be12979f12d88a5a764ae22959b92984a520349e069382d2681a3f0347c0e8ec1d1d01a370346c068cc0d190296f0b2d61659c14b18595f0b2b61655c2ca98194f0b29a0652c0ca4819470328a0650c1ca08393f07276164e4049b83933072620e4bc1c968192b032520649c0c928192303242021bc043580867010c60217c042d80857010a60213c04268084b010920211c04228084301082020fc041d8083701066020bc04168082b010520209c041280823010420207c040f0081b0102e0204c2c0904d6a13acc0b1b8263509c66058c413178262e83b6a0d6cc0ed340da483b450368212969a12c84a56094a21291999228494d03292165140ca08593907262021342425008490f0900211804228084401082020782c092e25409480020901e3506c66136d426d9825af3435d606aa12d48153709a6a134cc0a989992b302550749c0e9281d2303a420947c128f42ca4839410725a164a41c92839210105ac80a80414878280104c020940412008210103c16048052e04a3c05adc275a84eb302d62138d427199822f2a45d076d41ad981dae81b59076aa06d444d3509a66094bc1297425273024909484b490559200595d032b2165540ca8859390726202174042c80855010a2020782c092e25c076b41ad58252d09a565849c129342c9c83931092540e498040f058120f050020901e3506c66096ba12d6825ab2d355566a80a9b8253509a66054c412978252e83a4e074940e9181d212a23e0947a165241ca08392d09254164a46c94039260724a0e4901c908082d010520209404108081e0b0240b17c4e2d89c57058a60ad7c1dad83b5a076ae1ad5815a983b4f076960ed1c1da182a5f134b62695c1529b524f62496bc91d492181a3f074760e8dc1d198295f0b2b61655c14a98594f0b2961651c2ca18393f07276164e4049b83933072620e4bc0c9583927072460217c042d80857010a60213c04258084701086020fc041d8083701066020bc041580827010460207c040f0081b0102e0204c2c0902d6f13ad62759c16b181c6f138d60719c163181c5f988b60715e422982b6f056dc16dac4db505b670b6cc0ad8c15b105b5f096bc16d6e31ad05b570b6ac16d4c25a905b4f0b69c06d2c0da505b490369006d1c0da305b436c68416d0541a002a6f074d60e9a81d3386a66054c60e97c1d2d83a57074a60e93c0d2581a47074860e8fc2d1f03a3d052de165ac2cb3829630b2be1656c2cab859530b29e0652c0ca3859430727e0e4f81c9e8392f0725c0e4ac2c9483923072440e48404378086b010ce0218c042f8085b010ae0214c04278084b0108e0210c041f8083e0107a020f0041d808390106e020d4041985832010621e0c004178082b0104e0208c040f8081e010360205c04098581205ade0b5b816b682d6709aca0b58c16b102c67058cc13194162f82c5e058ba06dbc15b581b67056c606d7c25ad81b57096a606d3c0da684b4b2969206d1c0da284b43096820a9bc153582a67054c61297c1d2d84a57074a61293c252683a4b074921291c352283a4307482468fc0d1d81a37074660a5bc14b582967052c61257c24ad84957092a61253c24a68494b132921251c2ca28494309282164fc0c9d81937132660e4bc4c9585927072460a1bc143582867050c61217c242e8485b090ae1e15424298484f0909a1212c3c24848470f08a1210c24208783f03076060dc3c198382f0f0561e09c1c118081f0103c02074163501c66118b4071580db702b6a036cc06d880daf02b5a036ac06d480da708b4d034920e904351e83a390d46a0e8c40ca4899410b27a264e42c9a899310f0ba1e1543c26818450f07a1e0e43c1a878310103c0207416b784d6e05ada0b1bc163702c6d058be0b178162d84c59058a60b148162881b6f036da22dac5db481b67036ca2ed8d29b081b5f056b606d5c15a981b4f1169606d1c25a18ba6f0d4da0e9ac1d3488a670d4ca0e98c1d3082a5f054b60a95c152984a4f074962291c1d2191a3f03476068dc1d198596f0b2da225ac4cb4859670b2ca2658c4cb08295f052b60a55c14a98494f112961651c24a18593f03276064dc4c998392f132561649c1c918786f0f0da1e1ac3c34878670f0ca1e18c3c308285f050b60a15c14298484f0f09a1e12c3c2387845090861e0fc0c1d818370f0660e0bc3c1587827070460207c040f0081d03adc075a80eb302d62058d40b198462f08c5d036ba06d640daa81b510369206d04352e83a590d4aa0e9442cae889590b2aa265443c2e878590f0aa1e144040f0081d05ade0b5ac16b382d63038de071b80e3681c67038ca0718c163101c5f038b6851680e2b81c56038a606d9c0db301b65276be12d787dad8bb5a276ae8cd587da984b520369e06d3815a682a6f054d60a99c153191a5f074b64695c1d2981a4f034960691c0d218fa3f0d47a0e8ec1d1c91a370d46a0e8cc1d188296f052d60a59c14b18595f132b61655c4ca98194f032960651c0ca18593f0b27a264ec4c9c859370b26a264cc4c988392f132561649c1c918286f050d60a19c14318785f0f0b61e15c3c298184f0f09a0612c0c2381845030861e0fc3c1e8783b0f0721e0dc3c1a878330f0620e0bc3c1587827070460207c040f0081d058dc0b1b4763282c62038ac071540db301b65096bc4ed7475aa84b520569a12d2815a302b45056881e1743c2a8784d0f0943a1183c22a00440103c020740d2b01a550949c12908162f84c5b118ae0b14c0daf81b5b406b406d5c0dab01b530369e06d3805a581b470368612d08152f92a5b254ae0a94c0d2781a4b0348e1290c0d1f81a3b0346e068cc14af8395b2a2ae0a54c24a78394b1128e0e50c0c9f8193b0326e064cc94978392b2524e0e48c142f8985b0b0ae0a14c24278884b0b08e1210c0c1f8183b0306e060cc2c178082b010520209c0411808210703e2a06c2c0b83813 18 262143 8 255 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9680656088d509fbf371da5c406691019e8b5f3117a8456709590155c1134464c4190f4436ba4d6092bd38af002b8089da11df30699c0c5c4300206ea407a801e00020b006040003 0xc6c05af8135e016ba02d70bcad00b580463e04c7005cfd899e85f3b02e72c2af57d5d866b70cd6d038da071a40e3281c61038b20714435b683b690d6ca0ed846dae8db55036920ed04253681a69034ca06984652c8ca510b49a069280d2301a45052fc325eae8bb02972092dc125b424b60495e112b43256444ac04952192a2325400ca70594d0727c324e86c9b039320325c064b4043680869010ca02184042c808510105c32088040e808190102a0204416b782d6e11ad62f5a846b388d6605ac60b588163784c6b1d8d42319c463302c63118be23178462e81b6f036d606d9c0db181b5f036ba06d6c0dac81b57036aa06d4c0da881b4f0369606d240da381b43036820a9bc1d358da67054c62297c352e83a5b074b22295c352a83a53074a21293c6d2683a4b1148e229141d2181a3f03476068dc0d198296f132d61659c14b18495f092ba0656c0cac81957032aa0654c0ca88494f11296225240ca38494319282064fc0c9d81937012660e4bc54958592707246021bc043580867010c60217c042e8085b010b20215c042a80853010a20213c0425808490108e0210c04208083f01076020dc04198082f010560209c04118081f0103c0206c040b80813060240b5bfe2b5f756705ac6071bc0e3581c67038c60717c0e2d81c57038a60adbc1db58db67056c636d7c1dad8db57076a606d3c0da581b490368e06d0c1da082a6f134d61699c153185a5f194b61695c652981a4f0b49a0692c0d2501a470348c069141d1f8aa3b0b46e0e8cc14b78296e192d7d85aba0b3eb166052c60a58b20af8495e192b78c56ae0abdb156192a6125480ca78194e0b29a0e4fc1c9f0c93b0d274364dc349b0393307264064bc0c970192d010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b80415808270104608088040f8081d0103602064040b80815010260204454a606948152881a5003c240084405cfc0b9f4273a82e7205aec135d416b702d6d038bb651640e2a84c51076ba0ed641daa83b510d69c0ed08252e89a590b4aa129441d1f03a3d0b46a0e8c814bf0297a052ec0a5c824b70496a092cc1258824af0495d092b81256834ac86958092ac1a55454aa04952092a21254054a70194a0328c1a5081c9b059350725c0e4b4042e80859010aa021440417098220103a02064040a80811076a01ad301da00ca480b4882a5700caa0a94c0d2902a51034a004e7e05cfa0b5f816be82d6e09ad20b58816b081c7d178f2071d6ba3886b7e076fa1adf01dbc83b75076e40edc41db806b4e07684169f44d3c85a75134e20e8f81d1e85a35074642a5f834be8a97c0d2f41a5e434bc089760d2ea225d034b9069710d2e00a5b814b502966052c41257834ad08956092a42a5380ca5019460d2840e4d82c9a8392e0725a021f4043c80875010e2020b84c110081d010320205404088a96c0d2d02259034b001d7e03afa075d416b95356a03acc071d80e3a84c6e178d555198263101c5e058ba06d780da903b4d076920ed141da085a4d13492169144d2083a3e0747a168d41d190297e052f40a5d814b90496e0d2d42a59824b10195e032b4065580ca90a94e0d29a2a53034a5069490d2902a51834a28a9440d2841a50434a0039360b26a0e4b81c968084d010920211404208082e1304402074040c80815010220b15054be06978152e81a5c29abd01d7603adc075b40eb284d62058fc2f1ea923b02c72038cc071940e2f04c5d036bc06d481da683b490768a0ed042d268aa490b48a2a9041d1f03a3d0b46a0e8c814bf0697a152ec0a5c824b70696a112cc125880caf0195a032ac0654844a70694d112981a52834a4869481528c1a51454a2069420d2821a5001c9b059350725c0e4b404269784a010921e120042300845010880210404170a8220103a02064040a808110d6f80edc054be06978152e81a5c00eb684d6a03acc07594163f04c7aa08ec0b1c80e3701c6d038bc131740daf01b520769a0ed241da283b410949a1292855248ca480948c169142d2204a410747c0e8f42d1a83a32052fc1a5e854bb02972092dc125a824b304962032bc065680cab019520929c1253424a60494a0d2921a52024a306945152881250824a0849400726c164d41c970392d0109a021240422808410105c2a088040e808190102a0204416b7d856bacace0b58c0e37d446b038ce0b18c0e2fd145b038af3d14c15b783b6b076ce0ad8c1daf83b5b076ae0ed4c1da786b4e0369606d1c1da183b42054de269ac2d3382a630b4be2a96c2d2b8aa530b49e0692c0d238aa430747e0e8f81d1e83a370b46a0e8cc1d190296f052dc1a5ac34b506967152cc0a58c14b10695f092bc1a56c34ad06957152ac1a54c24a90694f1529c0652c0ca5019470328c1a50c34a1039370726c164d41c978392e0725a021bc043580867010c60217c042d80857010a60213c04258084701086020fc041d8083701066020bc04170082b0104e0208c54110081f0103a0206c040c808170102a0204c040881b588a6a016d3095a405b441168002110b41e0783013af4075d80eb701d6d03aca13588163f09c7a138ec0b1c80e3301c65038bc1317415bf09b7a0b6ec0adc825b708b6a0b6cc12d880daf01b5a036b206d600dab01b520b6a310d402da705b4d0b6984ad282da492b480b68c16d142da208b420b68222d001d3d06a760749a0e9241d2283a410b47c0e8f42ca6859490b28a165041c9f0393d0725c164a41c91039210109b341280424878480108c021140422008410107c020f4041e008390106a160c80418878300103c1604a592a01a3c098b4071581db506b66054dc269a84d3302a62034bc06968252b01a520349c069280d2481a480348c0690a512083a3e074740e8d81d190392d092520e4941c908082d010520209404108081e0b024075b426b501d6603aca0b1f8263d09c76058e4071b80e3681c5e098ba0adf84dbd05b76056e412db825b504b66096c406d780dad01b59036b006d580da905b51866a012d3825a684b4c0969416d2649a404b460b68a16d1025a104b41096800e9e8353b03a4d074920e9141d2085a3e0747a1253424a5059491b290125182ca285944092820e4f81c9e8392e0b2520e4881c908084d010920211404208083e0107a020f0041c808350b064020c43c180081e0b024231680e2b02b6e136d426d9815b101b5e0b6b406d580da901b4e1169a0e9a8353303a3d074720e8d41d188593d09272164d424988083d01072020d404188081e0b0240b5bc16b704d6b11ace0b58c16b101c6f138d60719c163181c5f118b60715c262982b6f076d60eda81db386b66056c60ed7c1dae83b5b076ae0ed541da983b4f0369606d1c1da182a6f054dc229ac453508a67134cc0a98c153105a570b4ac169544527c724e03496069280d2381a4611486229081d1f83a3e074760e8e81d1b83a36074660e8c814b78596b0b2ce0a58c24af8595d072b61655c2caa849530b29e0652c0ca3859430727e0e4ec049b839330725e0e4b42495849290724e0e4941c9183921010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b40415808290104e020940411808210103e02078040d808170102616048252200844058dc271a84e3302c62038ac071541db506b660769a0ed241da283b41134d426998252f4225d7a4aa129482d2684a4a09492129182d2284a440b482165342ca4859450b282164e41c988084d8a094021243c24008460108a0211004208081e0b0240b1b8263509c66058c4071780e2e83b6a0d6cc0ed341da483b450768212974252d04a56784aa22950252684a4a54492129182d2285a44094821253424a5059491b290125182ca28594409282164e41c988084d010920211404208081e0b025091a0263001c5c0b8b007150262840268094c0229503c2c00854744a822950052204948 18 262143 7 127 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xaff5d7c067a893d00980d4ba0e4138fcc866afb2819567ca9835480a9819460ca3005140a8a013e0e67ef338099410c2106100304096e28718c0763020300a0c05000005 0x16b789d6b13ace0b58c0e3781c6b038ce0718c0e2f81c5b038ae0714c15b782b6e0b6d616da82db389b66056c60ad882daf84b5e0b6b616d682dabff3560b6a612d480da781b4e0b69a0a9bc1d3589a67054c62a97c1d2d8aa57074a60693c0d2581a4703486168fc2d1e83a3b07472168dc351a83a33074620a5bc2cb585967052c61657c2cad859570b2a60652c0ca5019490328e065180ca1859410326e064d80c9a8392f0b2561649c1c918086f010d60219c04318085f010b60215c04298084f010960211c04218083f0107a020ec2c1d008390f070020dc041b0083501068020cc04188082f010560209c04118081f0103c0206c040b808130b02412570173f02e7d09cea0b9c816bb04d7505adc0b5b40e2e81c59038aa0714425ae83b590d6aa0ed440da483b41094ba269642d2a84a510b49a069280d2301a45052fc0a5e814bb02972092dc125b424b60496a092cd8459474b204962092bc1257424ae0495a192b23256024ab7d1551d2a81254824a8849500329c165341c9f0693a0d26c0e4c80c970192d010ba02164042a808510105c26088040e808190102a020441da483b410b49bec9284d2305a45052d40a59b50ae8895a112ad8055444aa0594d11294225182ca2859440727c0e4c80c970192d0105c26088040e80815038f8171c044ba02d6d05ad20b59416b082c6d098d20b194163081b6d036d206d940db086a6d074d21a9941d3081a3907462065b40cb485965032c2021b4043480865010c2020784c0904e7e05cfa0b5f816be82d6e09ad20b58816b081c7e038fa071f00e3c81c75178e4071c7d23806b7d076f21add41db881b4907682169f44d3c85a75134e2169340d2501a460348a2e5fbc8bef817c112f42e5e444bc08976172ea225d05cb90c971192e00a5b814b502966052c41257b48ae8495c112b42255af8aa88954092a4065382ca68393e0d2741a4d81c990192e0325a021f4043c80875010e2020b84c110081d0103202054040882d6f05ad60b59c16b181c6f038d60719c0e3181c5f038b60715c0e2982b6f056d60ad9c15b18db5f076b636d5c1da981b4f0369606d1c0da182a6f034d60a99c153185a5f134b61695c4d2981a4f034960691c052183a3f13476168dc1d1982967052cc3259464af8495e192b62256864ab88956192a6125480ca78194e1329a0e4fc1c9f0c93b0d274324dc349b0393307264264bc4c970c92d010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b80415808270104626088040f8081d0103602064040b80815010260204414b604968052c80a58338ae0895419cfc0b9f7aabe84d7917aea135c40e3e81c79038ea071c40e3481c610d6fa0ede435ba83b71056da36d940da483b41054fa069e40d3a81a71134d20a9842d2681a4a0348c0691414bf0297d052f80a5b814b50c969192d00a58814b082960ca2bc3256ae8ab0c9520329c165341c9f0c93a1b26c0e4c80c970192d010fa021e4043a808710105c26088040e808190102a0204426be72478118e9bd15392be04d70118e9991903c240084409cf9795f046366e460036f816dc37a3604d78dcae8231f369a401b44192900a51016b78cd6e05adbcd1bc4636f146b098d3c119c4632ec463098c20b17c162d82c57058a606dbc0db681b6b036d206d9c0db281b63036c206d7c0dad81b59036ae06d4c0da881b4f0369606d1c0da18da6f0d4da0e9ac1d348da670d4ca0e98c1d3082a5f054ba0a96c152b8da55054a63693c1d258da4707486068fc0d1d81a37034660a5bc14b68196b032d20659c0cb281963032c20a57c14ad89959032ae0a54c14a88594f132961651c4ca18193f03276064dc04998392f132561649c1c918086f010da021ac043480867010ca0218c04308085f010b60215c04298084f010960211c04218083f01076020dc04198082f010560209c04118081f0103c0206c040b80813130242255352380b978192e0225500e3e09c70052f80a5e044ba02970052d99859006b06757c09ae00b1f0163c08c74058e00b1b332320784801088139eb4b3b02d7e09af5a15d816b904d6e09ada071a40e3081c5d038b2071540e2884b6d1b6ca12d741dac86b55076a206d241da08ca69094c2069740d2c85a55034a2169340d2501a460348a0a5f864bd65176052e4125a864b48c968092cc1258824b084960092ac3255444aa0194e0b29a0e4f8649d0d93607264064b80c9680869010c202174242d008590f0b002158042a80854010a2020b864110081d0103202054040882d6f09ad62359c16b181c6f038d60719c0e3181c5f038b60715c0e2982b6f076d636d9c15b184b5f076b622d5c1da981b4f0369606d1c0da182a6f134d61699c153184a5f034b61695c252981a4f034960691c052183a3f15476168dc1d198296f052dc225ac44b508967172cc0a58c14b108957112ac225540ca78194e1129a0e4fc1c9f0893b0d274224dc349b0393307264224bc64970892d010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b80415808270104632088040f8081d0103622068040c878180102e02058040a80814010260204414be5e174092b80a56014aa02950092d83256024a802d70c08e0225e064b80495c 17 131071 7 127 11 2047 19 524287
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x88203102061ec3405717baa0f5441ea803ca1677838ec655c4693516f631e2b8dad6121292df4ccb28bbbcfbb79c2e9314e254fb498e212e8625a0647c7073788da1913dee1a9a41b738006d 0x9f35c00b4404c6c9e4649d35c08b4c109380293402d6f02d6b02d6702d6301c6f01c6b02c6a01c6701c6601c6301c5f01c5e01c5b01c5701c539745201b6f01b6e02b6b02b6a01b6701b6601b6301b62a435f04b5ea135b08b5aa035708b569c35304b5201b4f01b4e05b4d02a6f02a6b02a6702a630aa5f03a5b0aa5703a5301a4f01a4b01a4901a4701a4303a410aa3f06a3d03a3b03a390aa3706a3503a3303a310296f0296b00967029630595f0595b05957059530194f0594d0194b0194701945019430293f0293d0193b01939019370193501933019310392f0592b05927039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008130581205e7e02e7d05d7e08d7d08d7c04d7905d7505d7204d7104d7001c7d01c7901c7501c7102c6a01c6601c5e01c5d01c5504c5205b7e0eb7d12b7c05b7a05b7905b7805b7605b7505b7405b7208b7108b7002b6e02b6a02b6602b6201b5601b5501b4e04b4d06a7d03a7905a7503a7102a6d0aa6506a3d03a3906a3503a310297e0297d0296e0596902962029610895a059560593d0593905935059310087e0087d0087c00879008750587200871078700083d0e83a0083907838008360083500834008310081e0581201c5e01c5d01c5508c5202b6a02b6608b5604b5501b4e04b4d03a3903a310493d059350081e0581204c5d04c5a04c569845502b6a02b6601b5e01b5d04b4d04b4a05b4604b4505b4403a3903a310493d0493a0493605935059340081e0581202d6e02d6a02d6602d6201c5d01c5904c5501c5101b5d01b5901b5501b5102a6d0aa6506a5d03a5906a5503a510295d0495902955029510085d0085900855008510081e0581205d6e02d6d04c6904c6101b6901b6106a6d05a6502a5d0aa550596e0c96d0295e029520194a049460086e0086905862008610786005e7e02e7d05d7e04d7d9957c04d7904d7504d7204d7104d7001c7e01c7d01c7c01c7901c7505c7201c719747001c5d04c5a01c5601c5505b7e04b7d9637c04b7a04b7904b7805b7604b7505b7404b7204b7104b7002b6e02b6a02b6602b6201b5e01b5d01b4e04b4d06a7d03a7905a7503a7102a6d0aa6504a3d03a3906a3503a310297e0297d0296e0596902962029610495a049560493d0493a0593995138049360593505934049310087e0087d0087c00879008750587200871078700083d0083900835008310081e0581202d6f05d6e02d6d05c6fa546d05c6b04c6905c6705c6505c6304c6102c5f02c5b02c5702c5301b6f01b6d05b6b05b6901b6701b6505b639b36101b5f02b5b01b5702b5301b4f9a34b01b479434305a6f06a6d03a6b03a6905a6705a6503a6303a6102a5f02a5d02a5b02a570aa5502a530aa4f03a4b0aa4703a430aa3f01a3b01a3703a330296f0296e0296d0295f0295e0295b059590295302952029510594f0594b8e14a0594705946059430593f0193b01937059330392f0592b05927039230086f0086e0086d0086c0086b008690086700865008630586200861078600085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130581202d6f04d6b04d6702d6301c6f01c6b09c6a01c6701c6601c6301c5f01c5e01c5b01c5701c5304c5202b6f02b6e09b6b09b6a09b6709b6602b6302b6201b5f01b5e01b5b01b5a01b5701b5604b5304b5201b4f01b4e04b4d02a6f03a6b09a6702a6304a5f03a5b04a5703a5301a4f01a4b01a4901a4701a4303a410aa3f06a3d03a3b03a390aa3706a3503a3303a310296f0596b05967029630095f0495b04957049530194f0594d0194b0194701945019430593f0593d0193b01939019370193501933019310392f0592b05927039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008130581202d6f04d6b04d6702d6302c6f02c6e04c6b04c6a04c6709c6602c6302c6204c5f04c5e04c5d01b6f09b6b01b6702b6301b5f04b5b01b5704b5301b4f01b4d04b4b9234901b4701b4504b4304b4102a6f03a6b09a6702a6304a5f03a5b04a5703a5304a4f04a4d03a4b03a4904a4706a4503a4303a410aa3f01a3b01a3703a330296f0596b05967029630495b0495a05959049570495604953049510494704946059450593f0193b01937059330392f0592b05927039230086f0086b00867008630085f0085b00857008530084f0084d0084b0484a00849078480084700846008450084400843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130581201d7e01d7d01d7502d7208d6a01d6601c7601c7504c6e08c6a08c6604c6201c5e02c5d06b4d03b4906b4503b4102a7a02a7604a6e05a6d05a6504a6205a4d09a4905a4509a410297e0297a029760297205966059650195e0195a01956019520f94e0e94d0f94c0e94a0894908948139460e945139440b94208941089400393e0693a06936039320492e0492d0084d0084900845008410082e098220081d00819008150081102d6f02d6b02d6702d6301c6f02c6b01c6702c6301c5f08c5b01c5704c5302b6f02b6b02b6702b6304b5f03b5b08b5703b530db4f01b4b01b4703b4302a6f02a6e02a6d02a6b02a670ca6502a6302a6205a5705a5605a550ca4f01a4b01a4708a4303a3f08a3b0ca3703a330296702966059650495f0495e0995d0295b089570995504953049520994f0194b01947099430393f0993b09937039330292f0292d0492b0492a02927029260292502924029230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302d6f05d6e02d6d02c6f04c6b04c6905c6704c6304c6102c5f02c5b02c5702c5301b6f05b6b01b6705b6301b5f02b5b01b5702b5301b4f08b4b01b4704b4305a6f03a6b05a6703a6302a5f02a5d02a5b02a570aa5502a5304a4f03a4b08a4703a430aa3f01a3b01a3703a330596f0596e0e96d0295f0295e0295b0295702953029520594705946059450e93f0193b01937089330392f0892b0a927039230086f0086e0086b0086700863058620085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302d6f08d6e02d6d02c6f02c6d02c6b02c6905c6705c6502c6302c6102c5f02c5d02c5b02c5708c5502c5301b6f01b6d0eb6b0fb6901b6701b650eb630eb6101b5f02b5b01b5702b5301b4f08b4b01b4704b430da6f06a6d03a6b03a690da6706a6503a6303a6102a5f02a5d02a5b02a570da5502a5304a4f03a4b08a4703a430da3f01a3b01a3703a330296f0296d0496b04969029670296502963029610295f0295b099590295702953029510494f0094b05947049430593f0193b01937099330392f0992b05927039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130981202d6f04d6b08d6702d6301c6f01c6b01c6701c6301c5f01c5b08c5a01c5701c5601c5302b6f02b6e10b6b0fb6a10b6710b6602b6302b6201b5f01b5e05b5b05b5a01b5701b5601b5301b5201b4f01b4e08b4d02a6f03a6b0da6702a6304a5f03a5b08a5703a5301a4f01a4b01a4701a430da3f06a3d03a3b03a390da3706a3503a3303a310296f0996b05967029630495f0095b05957049530194f0194b0194901947019430c9410193f0193d0193b01939019370193504933049310392f0a92b05927039230086f0086b00867008630085f0085b00857008530084f0084d0084b0084700845008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008131081202d6f04d6b08d6702d6301c6f9046b01c6702c6301c5f08c5b01c5704c5302b6f03b6b0db6702b6304b5f03b5b08b5703b530db4f01b4b01b4703b4302a6f09a6b8f26a05a678e26602a6304a5f04a5e05a5d05a5705a5504a5304a5205a4f01a4b01a470ca4303a3f0aa3b05a3703a330296f0296e0896b0b96a0e9678d16602963029620595705956059551094f8c14e0194b0194a019470194608943631420393f0393e0893b0693a0d9370693603933039320492f0492e0492d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823050220081f0081d0081b008190081700815008130081102d6f04d6b08d6702d6301c6f01c6e01c6b01c6701c6302c6201c5f01c5b08c5a01c5701c5601c5302b6f02b6e09b6b09b6a09b6709b6602b6302b6201b5f01b5e08b5b08b5a01b5701b5601b5301b5201b4f01b4e05b4d02a6f03a6b09a6702a6304a5f03a5b08a5703a5301a4f01a4b01a4901a4701a4303a410aa3f06a3d03a3b03a390aa3706a3503a3303a310296f0596b05967029630495f0595b00957049530194f0594d0194b0194701945019430493f0493d0193b01939019370193501933019310392f0592b05927039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008130581202d6f02d6e05d6b09d6a05d6705d6602d6302d6202c6f04c6b08c6702c6305c5f05c5e8145d01b6f09b6b01b6702b6301b5f01b5d05b5b05b5901b5701b5505b538a35101b4f08b4b01b4704b4302a6f03a6b09a6702a6305a5f06a5d03a5b03a5905a5705a5503a5303a5104a4f03a4b08a4703a430aa3f01a3b01a3703a330296f0596b0996a0596705966029630495f0495e0495d0494f0494e0594b059490494304942059410593f0193b01937059330392f0592b05927039230086f0086b00867008630085f0085e0085d0085c0085b008590085700855008530585200851078500084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130581201d7e01d7d01d7502d7204d6a01d6601c7601c7504c6e04c6a04c6604c6201c5e02c5d06b4d03b4906b4503b4104a6d04a6a04a6605a6505a4d09a4905a4509a410297e0297a02976029720496e0496d0195e0495d8315c0195a019560195501954019520f94e0494d0f94c0494a04949049481394604945139440494204941049400393e0493a06936039320992e0492d0084d0084900845008410082e098220081d00819008150081101c7c0fc7001b7410b6407838008340fc7801c7401b7c02c6a01c6601b6e02b6a01b6601b6204b5e02b5a02b5602b5201b4e0fb4d01a4903a4106a3d03a3906a3503a310293d0993902935029310083d0083900835008310081e0981202d6f04d6e02d6d02c6f02c6d04c6b04c6902c6702c6502c6302c6102c5f02c5b04c5902c5702c5302c5101b6f01b6d8736b0fb6901b6701b65863638536101b5f02b5b01b5702b5301b4f04b4b01b4704b430da6f06a6d03a6b03a690da6706a6503a6303a6102a5f02a5d02a5b02a570da5502a5304a4f03a4b04a4703a430da3f01a3b01a3703a330296f0296d0996b08969029670296502963029610295f0295b099590295702953029510494f0494b0494a0494704946009430593f0193b01937099330392f0992b05927039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130981202c6e02c6d10c6502c6201c5a01c5601b6601b6504b5e04b5202b4d04b4a02b4602b4502b4406a3d06a3509939099311084a0084600839008310081e0981202d6f04d6b04d6702d6301c6f01c6b8346a01c6701c6601c6301c5f01c5e01c5b01c5701c5304c5202b6f02b6e10b6b0fb6a10b6710b6602b6302b6201b5f01b5e01b5b01b5a01b5701b5604b5304b5201b4f01b4e04b4d02a6f03a6b0da6702a6304a5f03a5b04a5703a5301a4f0da4d01a4b01a4701a4501a430da3f06a3d03a3b03a390da3706a3503a3303a310296f0996b05967029630495f0495b04957009530194f0194b0194901947019430c9410193f0193d0193b0193901937019350c933089310392f0a92b05927039230086f0086b00867008630085f0085b00857008530084f0084b008490084700843008410083f0083d0083b1083a00839078380083700836008350083400833008310082f0082b00827008230081f0081e0081b00817008131081202d6f04d6b04d6702d6301c6f09c6b01c6702c6301c5f04c5b01c5704c5302b6f03b6b09b6702b6304b5f03b5b04b5703b530ab4f01b4b01b4703b4302a6f05a6b09a6a05a6705a6602a6304a5f04a5e04a5d04a5705a5500a5300a5205a4f01a4b01a4705a4303a3f05a3b05a3703a330296f0296e0896b0896a089670996602963029620495704956059550894f1094e0194b0194a019470194608943089420393f0393e0893b0693a089370693603933039320092f0092e0092d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823058220081f0081d0081b008190081700815008130081102d6f04d6b04d6702d6301c6f8846b01c6702c6301c5f04c5b01c5704c5302b6f03b6b0db6702b6304b5f03b5b04b5703b530db4f01b4b01b4703b4302a6f09a6b05a6702a6304a5f04a5d04a5b04a5a04a5704a5605a5505a4f01a4b01a470ca4303a3f0aa3b05a3703a330296f0296e0496b0496a049678416602963029620495f0495e0495d0494f8214e0194b0194a019470194604943049420393f0393e0493b0493a049370693603933039320492f8112e0492d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823040220081f0081d0081b008190081700815008130081102d6f02d6e08d6b09d6a08d6708d6602d6302d6202c6f04c6b08c6702c6305c5f05c5e05c5d01b6f01b6b01b6701b6301b5f01b5d01b5b01b5901b5701b5501b5301b5101b4f01b4b01b4901b4701b4301b4102a6f03a6b09a6702a6308a5f06a5d03a5b03a5908a5706a5503a5303a5104a4f03a4b08a4703a4301a3f01a3b01a3701a330296f0596b05967029630195f0195d0195b01959019570195504953049510494f0594d0194b0594705945049430093f0193b01937019330392f0592b05927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b008170081305812 19 524287 7 127 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5fd32467bb3becbc2b2612c686ad8867bf599ca62fef7eda5da426e50982ed52dbd49045240146064dc78ffef329aca7462151050e910e680b7101c200681018040306000180000 0x2d6f04d6b04d6702d6301c6f10c6b01c6702c6301c5f04c5b01c5704c5302b6f03b6b03b6702b6300b5f03b5b03b5703b5303b4f01b4b01b4703b4302a6f09a6b0ca6a05a670aa6602a6304a5f04a5e03a5b04a5704a5304a5205a4f0aa4e01a4b01a470aa430ca4203a3f03a3b03a3a03a3703a3603a330296f0296e0c96b0c96a0c967bf16602963029620395f0395e0395b0395a049570495603953039520c94f1094e0194b0194a01947019460c9430c9420393f0393e0393b0393a039370393603933039320492f0492e0492d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082900827008230a822008210b0200081f0081d0081b008190081700815008130081102d6f04d6b04d6702d6302c6f02c6e04c6b04c6a04c67c346602c6302c6203c5f03c5e03c5d01b6fc236b01b6702b6301b5f04b5b01b5704b5301b4f01b4d04b4bc034901b4701b4504b4304b4102a6f03a6b03a6702a6303a5b03a5a03a5903a5704a5603a5303a5103a4704a4603a4503a3f01a3b01a3703a330296f0d96b0a967029630495f0495b04957049530494f0494d0494bbe149049470594504943049410a93f0193b019370d9330392f0392b03927039230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130a01202d6f02d6d02d6b02d6708d6502d6302c6702c6606c6502c5f02c5e03c5b03c5a02c5702c5602c5302c5201b6f02b6b01b6702b6301b5f08b5b01b5704b5301b4f01b4d0eb4b0eb4901b4701b450eb430fb4102a6f02a6d02a6b02a6703a6502a6303a5f03a5b00a5703a5303a4f03a4d02a4b02a4902a4702a4502a4302a4103a3f01a3b01a3703a330296f0296b0d9690296702963029610495f0895b08957049530994f0594d0d94b0c94909947059450d9430c9410993f0193b019370d9330392f0392b03927039230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131181202e7e02e7a02e7602e7203d6e03d6d01c7e01c7d01c7502c7201c6d01c6901c6501c6108c5a01c5601b7601b7506b6e13b6d13b6c06b6a06b6906b6806b6606b6506b6406b620fb610fb6004b5e08b5a08b5604b5201b4e02b4d02a7a02a7604a6e03a6d04a5e03a5903a5203a5103a3d03a3903a3503a310596d0696905965109610593d0d939059350d9310086d0086900865008610083d0083900835008310081e1181202c7c0fc740eb5c02b4c01c7c02c7002c6002b7c0fb6802b600fd6e02d6d08c6d01c6901c6501c6101b6e01b6d01b6901b6502b6201b6102b6001b5e01b5902b5201b5108b4a01b4603a6d01a6901a6501a610596d0c969059650c9610086d0086900865008610081e1181202d6f04d6b08d6702d6301c6f01c6e01c6b01c6701c6302c6201c5f01c5b08c5a01c5701c5601c5302b6f02b6eba36b0fb6ab9367b836602b6302b6201b5f01b5e03b5b03b5a01b5701b5601b5301b5201b4f01b4e06b4d02a6f03a6b03a6a03a6706a6602a6303a5f03a5b00a5703a5301a4f03a4d01a4b01a4701a4501a4303a3f03a3d01a3b01a3901a3701a3501a3301a310296f0d96b0a967029630495f0895b08957049530194f0194b0194901947019430d9410a93f0593d0d93b0c9390a937059350d9330c9310392f0392b03927039230086f0086b00867008630085f0085b00857008530084f0084d0084b0084700845008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b0081700813090120cd6e02d6d08c6d04c6908c6504c6104c5902c5101b6d0fb6901b650fb6103a6d03a6903a6503a6102a5d03a550296e0296d06969029650296202961029600295e0995902952029510894a089460086e0086d0086c00869008651186200861078600081e0981202d6f04d6b08d6702d6301c6f10c6b01c6702c6301c5f08c5b01c5704c5302b6f03b6b03b6702b6303b5f03b5b00b5703b5303b4f01b4b01b4703b4302a6f02a6e09a6b05a6702a6302a6204a5f08a5b08a5a05a5708a5603a5305a4f01a4b01a470aa4303a3f03a3b03a3a03a3703a3603a330296f0296e0c96b0c96a0c967b616602963029620495f0495e0395b0395a039570395603953039520c94f1094e0194b0194a01947019460c9430c9420393f0393e0393b0393a039370393603933039320692f0692e0692d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b00827008230a8220081f0081d0081b008190081700815008130081102d6f02d6e06d6bbc56a06d6706d6602d6302d6202c6f04c6b08c6702c6303c5f03c5e03c5d01b6fbb36b01b6702b6301b5f01b5d06b5b06b5901b5701b5506b53b735101b4f08b4b01b4704b4302a6f03a6b03a6a03a6706a6602a6303a5f04a5e03a5d03a4f04a4e03a4b03a4903a4303a4203a4103a3f01a3b01a3703a330296f0d96b0a967029630695f0595d0695b06959069570595506953b51510494f0894b08947049430a93f0193b019370d9330392f0392b03927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130801202e7e02e7d04e7502e7202d7604d7502d6e02d6d01c5d01c5901c5501c5102b7e02b7a02b7602b7204b6e04b6a04b6604b6204b5e04b5d04b5c04b5a06b5906b5804b5606b550eb5404b5204b5104b5001b4e03b4d02a7a02a7603a5d03a5903a5503a5101a4a01a4901a4603a4101a3601a350495d0d95905955049510593daf139059350693106929039210085d0085900855008510083d0083900835008310081e1181204e7e02e7d02d7e02d7d02d6e04d6902d6202d6101c7d01c7901c7501c710bb7e06b7d15b7c06b7a06b7906b7808b7606b7508b7406b7206b7106b7002b6e02b6a02b6602b6204b5e06b5a08b5604b5201b4e03b4d03a7d03a7903a7503a7102a6a02a6601a4a01a4901a4603a4101a3601a350597d0b979059750d9710593dad139059350693106929039210087d0087900875008710083d0083900835008310081e1181202d6f06d6e02d6d11c6f08c6d11c6b04c6911c6708c6511c6304c6102c5f02c5b02c5702c5301b6f01b6d01b6b01b6901b6701b6501b6301b6101b5f01b5b01b5901b5701b5301b5101b4f01b4b01b4701b4301a6f01a6d01a6b01a6901a6701a6502a6302a6102a5f02a5d01a5b02a5703a5502a5303a4f03a4b03a4703a4300a3f01a3b01a3701a330996f0596d0d96b0c96909967059650d9630c9610295f0295b02957029530994f0d94b099470d9430193f0193b01937019330392f0392b03927039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131181202d6f02d6e08d6b0bd6a08d6708d6602d6302d6202c6f04c6b08c6702c6306c5f06c5e06c5d01b6f01b6b01b6701b6301b5f01b5d01b5b01b5901b5701b5501b5301b5101b4f01b4b01b4901b4701b4301b4102a6f03a6b03a6a03a6706a6602a6301a5f01a5d01a5b01a5901a5701a5503a5303a5103a4f03a4d01a4b03a4703a4503a4300a3f01a3b01a3701a330296f0d96b0a967029630895f0595d0895b089590895705955089530c9510494f0894b08947049430193f0193b01937019330392f0392b03927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813070120495c0c9580e9540495005a7c0ca70ae17c08978089740c9700cd6e02d6d08c6d04c6908c6504c6101b6d01b6901b6501b6101b5d01b5503a6d03a6903a6503a6102a5d03a550296d06969029650296109959029510086d0086900865008610081e0981202d6faf56bad56702d6301c6f01c6b01c6701c6301c5f01c5b01c5701c5302b6f03b6b03b6702b6303b5f03b5b03b5703b5300b4f01b4b01b4901b4701b4303b4102a6f09a6b05a6702a6305a5f0aa5b05a570aa5301a4f01a4e01a4b01a4701a4301a4203a3f03a3b03a3a03a3703a3601a330296f0296e0c96b0c96a0c967ac16602963029620c95f0495e0c95b0895a0c957089560c953049520194f0194e0194b0194a019470194601943019420393f0393e0193b0193a019370193601933019320692f0692e0692d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b00827008230a8220081f0081d0081b008190081700815008130081102d6fb356bb256702d6301c6f01c6b01c6701c6301c5f01c5b01c5701c5302b6f02b6e06b6b06b6a06b67b136602b6302b6206b5f04b5e06b5b06b5a06b57b035606b5304b5201b4f01b4e03b4d02a6f03a6b03a6a03a6706a6602a6303a5f03a5b03a5703a5301a4b01a4a01a4901a4701a4601a4303a4101a3701a3601a350296f0d96b0a967029630a95f0d95b0a9570d9530194f0194b01947019430693f0593d0693bab139069370593506933069310392f0392b069290392703923039210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008130601202d7a01d7601d6e01d6d01d6504d6202c7e02c7a02c7602c7201c6601c6501c5e04c5d06b4d03b4906b4503b4102a7e02a7d05a7502a7208a6a08a6605a4d09a4905a4509a4102976059750496e0896a08966049620195e0195a01956019520894e0994d0894c0e94a099490c9480994609945099440894209941089400393e0693a06936039320292e0292d0084d0e84a0084907848008460084500844008410082e098220081d00819008150081101d6d04d6a01d6601d6502c7e02c7a02c7602c7201c6e01c6d01c5e04c5d04b4d03b4906b4503b4102a7e02a7d05a7502a7204a6a04a6604a4d04a4a09a490ca4804a4605a4505a4404a4102976059750496e0496a04966049620195e0195a01956019520494e0494d0494c0494a099490c9480494609945099440494204941049400393e0693a06936039320292e0292d0084d0084900845008410082e098220081d00819008150081102d6f02d6b02d6702d6301c6f02c6b01c6702c6301c5fa945b01c57a845302b6f02b6b02b6702b630db5f03b5b0db5703b530db4f01b4b01b4703b4302a6f02a6e02a6d02a6705a6502a6302a6205a5f09a5b8f25a05a5709a5609a5305a4f01a4b01a4709a4303a3f09a3b05a3703a330296702966059650995f0495e0995b0b95a099570995609953049520994f0994e0194b0194a019470194609943761420393f0393e0993b0693a099370693603933039320292f0292e0292d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823098220081f0081d0081b008190081700815008130081108c5a01c5602b6e02b6a02b6602b6201b5e05b5a01b5601b5201b4e08b4d06a3d03a3906a3503a310593d0493905935049310083d0083900835008310081e0581202d6f02d6e02d6b02d6a02d6702d6602d6302d6202c6f02c6b02c6a02c6702c6602c6305c5705c5605c5501b6f02b6b01b6702b6301b5f01b5d08b5ba635901b5701b5508b5308b5101b4f08b4b08b4901b4704b439934102a6f02a6b02a6702a6308a5f06a5d03a5b03a5908a5706a5503a5303a5104a4f03a4b03a4908a4703a4303a410aa3f01a3b01a3703a330296f0296b00967029630295f0295d0495b04959029570295502953029510494f0594d0294b0594705945049430593f0193b01937059330392f0592b05927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130581204c6001c5c04c50a336804b6008b5407858008549f35400b44a346c08c64a235c04b4c078380083401c6c05c609845004b6c08b589e350 18 262143 7 127 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa38e92d59e4d8d428738401107c060f00c160881c1103802060140b017fa1cff005fd80bda216c6eec3d517e892fd005f802b846d628e2a61f4a0ac74200b0b78f26f15c88254640f3b8001e 0x2d6f04d6b04d6702d6301c6f01c6b01c6701c6301c5f01c5b01c5700c5302b6f03b6b0db6702b6304b5f03b5b04b5703b5301b4f01b4b01b4701b4302a6f09a6b0ca6a05a679526602a6304a5f04a5e01a5b04a5704a5304a5201a4f01a4e01a4b01a4701a4301a4203a3f0aa3b0ca3a05a370da3603a330296f0296e0c96b0c96a0c967df16602963029620195f0195e0195b0195a049570495601953019520194f0194e0194b0194a019470194601943019420393f0393e0c93b0693a0c9370693603933039320492f0492e0492d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082900827008230c822008211c0200081f0081d0081b008190081700815008130081102d6f04d6b04d6702d6301c6f01c6b01c6701c6301c5f01c5d01c5b04c5a01c5701c5601c5502b6f02b6e04b6b04b6a04b67e036602b6302b6201b5f01b5e01b5d01b4f01b4e04b4d02a6f03a6bc626702a6304a5f03a5b04a5703a5301a4f01a4b01a4701a4304a3f04a3d03a3b03a3904a3706a3503a3303a310296fa816b94167029630495f0495b04957049530194f0194b01947019430493f0493d0493bde139049370593504933049310392f4f12b48127039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008131b01208c5a01c5602b6e02b6a02b6602b6201b5e06b5a01b5601b5201b4e08b4d03a3d03a3903a3503a310593d0c939059350c9310083d0083900835008310081e1a01202d6f02d6e02d6b02d6a02d6702d6602d6302d6202c6f02c6b02c6a02c6702c6602c6306c5706c5606c5501b6f02b6b01b6702b6301b5f01b5d08b5bdc35901b5701b5508b5308b5101b4f08b4b08b4901b4704b43cc34102a6f02a6b00a6702a6302a5f02a5d03a5b03a5902a5702a5502a5302a5103a4f03a4d02a4b03a4703a4503a4303a3f01a3b01a3703a330296f0296b02967029630895f0595d0895b0c959089570595508953089510494f0894b0894908947049430d9410993f0193b019370d9330392f0392b03927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b008490084700843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131901204c6001c5c04c50d936804b6008b541483800834d535400b44d946c08c64d835c04b4cd104800844078380083401c6c06c60cb45004b6c08b58d4350d003800834d535c0993400b4404c6cd446402b7c03b74d335c08b4c03a3802a340d93809934148480084407838008341283406b5002c6a01c6601c5eca45201b6e02b6a01b6601b6214b5ed135ad035614b5201b4e06b4d03a4d01a4502a3d01a3901a3501a31019490d9410993d0d939099350d93100849068410083600835008340d81e0781202d6f02d6b02d6702d6301c6f01c6b02c6a01c6701c6601c6301c5f01c5e01c5b01c5701c53c945201b6f01b6e02b6b02b6a01b6701b6601b6301b62da35f04b5ed735b08b5ad635708b56d235304b5201b4f01b4e06b4d02a6f02a6b00a6702a6303a5f03a5b03a5703a5301a4f03a4d01a4b01a4701a4501a4302a3f02a3d01a3b01a3901a3701a3501a3301a310296f0296b02967029630995f0d95b099570d9530194f0194b0194901947019430d9410993f0593d0d93b0c93909937059350d9330c9310392f0392b03927039230086f0086b00867008630085f0085b00857008530084f0084b008490084700843008410083f0083d0083bcf03a00839078380083700836008350083400833008310082f0082b00827008230081f0081e0081b00817008131601203e7e02e7d06d7e08d7d08d7c04d7906d7506d7204d7104d7001c7d01c7901c7501c7102c6a01c6601c5e01c5d01c5504c5206b7e0eb7d12b7c06b7a06b7906b7806b7606b7506b7406b7208b7108b7002b6e02b6a02b6602b6201b5601b5501b4e04b4d02a7e02a7d02a6e03a6902a6202a6103a5a06a5601a4e01a4206a3e03a3d06a3c03a3903a3503a3203a3103a300597d0697905975109710296d0a9650593d0d939059350d9310392d069250087d0087900875008710083d0e83a0083907838008360083500834008310081e1401201c5e01c5d01c5508c5202b6a02b6608b5604b5501b4e04b4d03a3d03a350d9390493100839008310081e1301206b4404c5d04c5a04c56cb45502b6d02b6a02b6604b6501b5e01b5d04b4d04b4a06b4604b4506b4403a3d03a3a04a3603a350d93904931ca04a0084600839008310081e1101202d6e02d6a02d6602d6201c5d01c5904c5501c5101b5d01b5901b5501b5102a5d03a5902a5502a5101a3e01a320595d0c959059550c9510085d0085900855008510081e1001204d6e03d6903d6203d6103d6006c5e04c5904c5204c5101b5e01b5906b5201b5104b4a01b4606a6e03a6903a6203a6102a5e02a5d03a4a04a4601a3e01a320596d059650392d069250081e0f01203e7e02e7d06d7e04d7dcc57c04d7904d7504d7204d7104d7001c7e01c7d01c7c01c7901c7506c7201c71c947001c5d04c5a01c5601c5506b7e04b7dc837c04b7a04b7904b7806b7604b7506b7404b7204b7104b7002b6e02b6d02b6c02b6a02b6604b65c736402b6201b5e01b5d01b4e04b4d02a7e02a7d02a6e03a6902a6202a6103a5a04a5601a4e01a4203a3d03a3a03a3903a3804a3603a3506a3403a310597d0697905975109710296d0a9650493d0d93905935049310392d069250087d0087900875008710083d0083900835008310081e0e01202d6f02d6b02d6702d6301c6f02c6b01c6702c6301c5f10c5b01c5710c5302b6f02b6b00b6702b6303b5f03b5b03b5703b5303b4f06b4e01b4b01b4703b4303b4202a6f02a6d02a6b02a6a02a6702a6605a6502a6305a5f09a5e09a5b05a5709a530ca5205a4f09a4e01a4b01a4709a430ca4203a3f03a3d03a3b03a3a03a3703a3605a3502a330296f0296e0296d0296b0296a0296702966039650396402963029620c95f0495e0c95b0895a0c957089560c953049520c94f1094e0194b0194a01947019460c9430c9420393f0393e0393d0293b0293a0293702936029350293402933029320692f0692e0692d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b00829008270082309822008210d0200081f0081d0081b008190081700815008130081102d6f03d6e02d6d06c6fdb46d06c6b04c6906c6706c6506c6304c6102c5f02c5b02c5702c5301b6f01b6d06b6b06b6901b6701b6506b63ce36101b5f02b5b01b5702b5301b4fcd34b01b47c634302a6f02a6e02a6d02a5f02a5e02a5b03a5902a5302a5202a5103a4f03a4b03a4a03a4706a4603a4303a3f06a3e01a3b01a3703a3303a320696f0596d0696b06969069670596506963c51610295f0295d0295b029570a955029530994f0d94b099470d9430993f0193b019370d9330392f0392d0392b0392706925039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130c01202d6f04d6e02d6d02c6f02c6d03c6b03c6902c6702c6502c6302c6102c5f02c5b04c5902c5702c5302c5101b6f01b6d11b6b0fb6901b6701b6511b6311b6101b5f02b5b01b5702b5301b4f04b4b01b4704b4302a6f02a6d02a6b02a6903a6703a6502a6302a6102a5f02a5d02a5b02a5703a5502a5300a4f03a4b03a4a03a4704a4603a4303a3f01a3b01a3703a330996f0596d0d96b0c96909967059650d9630c9610295f0295b02957029530494f0494b04947049430993f0193b019370d9330392f0392b03927039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131181202d7e02d7a02d7602d7203d6e03d6d01c7e01c7d01c7502c7204c6a01c6601c5d04c5a01c59c145801c5601c5501c5401c5101b7601b7504b6e04b6a04b6604b6204b5e04b5d04b5c04b5a0fb590fb5804b5613b5513b5404b5204b5104b5001b4e02b4d03a6a03a6904a6603a6104a5603a5503a3d03a3903a3503a310495d1095905955049510593d0d939059350d9310085d0085900855008510083d0083900835008310081e1181202c6e02c6d12c6502c6201c5a01c5601b6601b6504b5e04b5202b4d04b4a02b4602b4502b4403a3d03a350d9390d9311184a0084600839008310081e1181202d6f04d6b04d6702d6301c6f01c6bc146a01c6701c6601c6301c5f01c5e01c5b01c5701c5304c5202b6f02b6e12b6b0fb6a12b6712b6602b6302b6201b5f01b5e01b5b01b5a01b5701b5603b5303b5201b4f01b4e04b4d02a6f03a6b03a6702a6300a5f03a5b03a5703a5301a4f03a4d01a4b01a4701a4501a4303a3f03a3d01a3b01a3901a3701a3501a3301a310296f0d96b0a967029630495f0495b04957049530194f0194b0194901947019430d9410a93f0593d0d93b0c9390a937059350d9330c9310392f0392b03927039230086f0086b00867008630085f0085b00857008530084f0084b008490084700843008410083f0083d0083b1283a00839078380083700836008350083400833008310082f0082b00827008230081f0081e0081b0081700813148120cd6e02d6d04c6d04c6904c6504c6102c5d04c5501b6d0fb6901b650fb6103a6d03a6903a6503a6102a5d03a550296d04969029650296109959029510086d0086900865008610081e09812 19 524287 8 255 11 2047 20 1048575
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb5c6f6edb0d9ec183afe12bc86ae61ab882ad61a7c73913be116776bb5a46d5bfa53e6341fb4f6a22f9c48be5155b4520614604508212a304a01120104683039c4001c 0x2d6f00d6b02d6702d6301c6f01c6b02c6a01c6701c6601c6301c5f01c5e01c5b01c5701c5304c5201b6f01b6e02b6b02b6a01b6701b6601b6301b6201b5f01b5e01b5b01b5a01b5701b5602b5302b5201b4f01b4e04b4d02a6f02a6b02a6702a6304a5f03a5b04a5703a5301a4f01a4b01a4701a430ea3f06a3d03a3b03a390ea3706a3503a3303a310296f0296b02967029630495f0495b04957049530194f0194b01947019430993f0593d0e93b0c93909937059350e9330c9310392f5912b09927039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b0e83a00839078380083700836008350083400833008310082f0082b00827008230081f0081e0081b00817008131481202d6f00d6b02d6702d6301c6f02c6b01c6702c6301c5f04c5b01c5704c5302b6f02b6b02b6702b6304b5f03b5b04b5703b530db4f01b4b01b4703b4302a6f02a6b02a6a02a6702a6602a6304a5f04a5e02a5b04a5704a5304a5205a4f01a4b01a4709a4303a3f09a3b05a3703a330296f0296e0296b0296a029670296602963029620295f0295e0295b0295a049570495602953029520c94f1094e0194b0194a01947019460c9430c9420393f0393e0c93b0693a0c9370693603933039320492f0492e0492d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823098220081f0081d0081b008190081700815008130081102d6f02d6e02d6d02d6704d6502d6302d6202c6702c6604c6502c5f02c5e02c5d01b6f02b6b01b6702b6301b5f04b5b01b5704b5301b4f01b4d04b4bfc34901b4701b4504b4304b4102a6f02a6b02a6702a6304a5f03a5b04a5703a5304a4f04a4d03a4b03a4904a4706a4503a4303a41b323f01a3b01a3703a330296f0296b02967029630495f0495b04957049530494f0494d0494bfb149049470594504943049410993f0193b019377c1330392f5812b09927039230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008132601208c5400b4400844f935c03b4c03a4806a4401c5803c5003b4c03a5006a3c03a307b25009a4c0ca4001958089500594400b44008440ca4809a440496c02964f515c0594c02d6f02d6b00d6702d6301c6f01c6b02c6a01c6701c6601c6301c5f01c5b08c5a01c5701c5601c5301b6f01b6e02b6b02b6a01b6701b6601b6301b6201b5f01b5e02b5b02b5a01b5701b5601b5301b5201b4f01b4e08b4d02a6f02a6b02a6702a6304a5f03a5b08a5703a5301a4f01a4b01a4901a4701a4303a41f823f06a3d03a3b03a39f723706a3503a3303a310296f0296b02967029630495f0895b08957049530194f0194b0194901947019437a1410993f0593df613b0c9390993705935f41330c9310392f5712b09927039230086f0086b00867008630085f0085b00857008530084f0084d0084b0084700845008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008132501202d6f02d6b00d6702d6301c6f02c6b01c6702c6301c5f08c5b01c5704c5302b6f02b6b02b6702b6304b5f03b5b08b5703b530db4f01b4b01b4703b4302a6f02a6b02a6a02a6702a6602a6304a5f08a5b08a5a05a5708a5602a5305a4f01a4b01a4709a4303a3f03a3e09a3b05a3703a3303a320296f0296e0296b0296a029670296602963029620495f0495e0295b0295a029570295602953029520c94f1094e0194b0194a01947019460c9430c9420393f0393e0c93b0693a0c9370693603933039320892f0892e0892d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823098220081f0081d0081b008190081700815008130081102d6f04d6e02d6d02c6f02c6e02c6d02c5f02c5e02c5b04c5902c5302c5202c5101b6f01b6d08b6b0bb6901b6701b650bb63f336101b5f02b5b01b5702b5301b4f08b4b01b4704b430ba6f06a6d03a6b03a6908a6706a6503a6303a6102a5f02a5b02a5702a5304a4f03a4b08a4703a43b223f01a3b01a3703a330996f0596d0896b0b96908967059650b963f21610295f0295b02957029530494f0894b08947049430993f0193b01937771330392f5612b09927039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008132401201d6f01d6e01d6b01d6a01d6701d6602d6302d6201c6f02c6b02c6a02c6702c6602c6308c5f08c5e08c5d01b6f00b6b01b6701b6301b5f01b5d01b5b01b5901b5701b5501b5301b5101b4f01b4b01b4901b4701b4301b4102a6f02a6b02a6702a6308a5f06a5d03a5b03a5908a5706a5503a5303a5104a4f03a4b08a4703a4301a3f01a3b01a3701a330296f0296b02967029630895f0595d0895b089590895705955089530c9510494f0894b08947049430193f0193b01937019330392f5512b09927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008132301202d6f02d6b02d6702d6301c6f00c6b01c6701c6301c5f01c5b01c5701c5302b6f02b6b02b6702b630db5f03b5b0db5703b5301b4f01b4b01b4701b4302a6f02a6b02a6a02a6702a6601a6305a5f09a5b05a5709a5301a4f01a4e01a4b01a4701a4301a4203a3f09a3b05a3703a330296f0296e0196b0196a019670196601963019620c95f0495e0c95b0895a0c957089560c953049520194f0194e0194b0194a019470194601943019420393f0393e0c93b0693a0c9370693603933039320992f0992e0c92d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823098220081f0081d0081b008190081700815008130081102d6f02d6b02d6702d6301c6f01c6e01c6d01c6701c6501c6302c6201c5f01c5bed45a01c5701c5601c5301b6701b6601b6513b5f04b5e0fb5b0bb5a13b57f03560fb5304b5201b4f01b4e02b4d02a6f02a6b02a6702a63c225f03a5bbb25703a5301a4f01a4b01a4701a430fa3f06a3d03a3b03a3913a3706a3503a3303a310296f0296b02967029630995f9015b09957881530194f0194b01947019430993f0593d1393bef13909937059350f933761310392f5412b09927039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008132201202d6f02d6b02d6702d6302c6f02c6e02c6d02c6b02c670ec6502c6302c6201c5701c5601c5501b6701b6601b6504b5f04b5e13b5d02b5b08b570eb5504b5304b5202b4f02b4d04b4b04b4a02b4702b4602b4502b4402b4302a6f02a6b02a6702a6304a5f03a5b08a5703a5308a4f03a4b0ea4703a430fa3f03a3b13a3703a330296f0296b02967029630495f0895b08957049530894f0e94b09947089430993f1393b099370f9330392f5312b09927039230086f0086b00867008630085f0085b00857008530084f0084b0e84a0084700846008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008132101202d6f08d6e02d6d01c6f01c6d01c6b01c6901c6701c6502c6302c6102c5f02c5d01c5b02c5708c5502c5301b6f01b6d01b6b01b6901b6701b6501b6301b6101b5f01b5b01b5901b5701b5301b5101b4f00b4b01b4701b430ea6f06a6d03a6b03a690ea6706a6503a6303a6102a5f02a5b02a5702a5304a4f03a4b08a4703a4301a3f01a3b01a3701a330996f0596d0e96b0c96909967059650e9630c9610295f0295b02957029530494f0894b08947049430193f0193b01937019330392f5212b09927039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813148120cd6e02d6d08c6d04c6908c6504c6101b6d01b6901b6501b6106a6d03a6906a6503a6102a5d0da550296d08969029650296109959029510894a089460086e0086d0086c00869008651486200861078600081e0981202d6f04d6b08d6702d6301c6f01c6b01c6701c6301c5f00c5b01c5701c5302b6f03b6b0db6702b6304b5f03b5b08b5703b5301b4f01b4b01b4701b4302a6f09a6b05a6702a6304a5f08a5b08a5a05a5708a5601a5301a4f01a4e01a4b01a4701a4301a4203a3f0aa3b05a3703a330296f0296e0c96b0c96a0c967eb16602963029620495f0495e0195b0195a019570195601953019520194f0194e0194b0194a019470194601943019420393f0393e0c93b0693a0c9370693603933039320892f0892e0892d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b00827008230c8220081f0081e0081d0081c0081b008190081700815008130c812008110781002d6f04d6b08d6702d6301c6f01c6b0ec6a01c6701c6601c6301c5f01c5e01c5d01c5701c5501c5304c5202b6f02b6e08b6b08b6a08b670eb6602b6302b6201b5701b5601b5501b4f01b4e04b4d02a6f03a6b0ea6702a6304a5f03a5b08a5703a5301a4f01a4b01a4701a4308a3f08a3d03a3b03a3908a3711a3503a3303a310296f0e96b0e967029630495f0895b08957049530194f0194b01947019430893f0893d0893b12939089371293508933089310392f1792b4d127039230286f0786b07867028630085f0185b00857008530084f0084b0084701843008370083600835008340382f0782b07827038230781f1681e0781b07817078130781202d6f04d6b08d6702d6301c6f01c6bed46a01c6701c6601c6301c5f01c5e01c5d01c5701c5501c5304c5202b6f02b6e08b6b0bb6a0eb67ec36602b6302b6201b5701b5601b5501b4f01b4e04b4d02a6f03a6bcd26702a6304a5f03a5b08a5703a5301a4f01a4b01a4701a4308a3f06a3d03a3b03a3912a3706a3503a3303a310296fa916b9a167029630495f0895b08957049530194f0194b01947019430893f0593d1293bea139129370593508933631310392f5112b4c127039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083be903a00839078380083700836008350083400833008310082f0082b00827008230081f0081e0081b00817008131e01203e7c04d6c02d6003a7806a7406a5400b6c06a6c03a6003e7ce657c0ec7c01c7001b7c0eb7006a6c03a600997ce51700087c0787000d6009a7c0ca7005974e31640ca7809a740597c02d6f04d6e02d6d02c6f02c6d01c6b01c6901c6701c6501c6301c6102c5f02c5b04c5901c5702c5302c5101b6f01b6d01b6b01b6901b6701b6501b6301b6101b5f01b5b01b5901b5701b5301b5101b4f01b4b04b4a01b4701b4600b43e726f06a6d03a6b03a69e426706a6503a6303a6102a5f02a5d02a5b02a57c725502a5304a4f03a4b04a4703a4301a3f01a3b01a3701a330996f0596de216b0c9690996705965e11630c9610295f0295b02957029530494f0494b04947049430193f0193b01937019330392f5012b09927039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131d0120cd6e02d6d04c6d04c6904c6504c6101b6d01b6901b6501b6106a6d03a6906a6503a6102a5d0da550296d04969029650296109959029510086d0086900865008610081e09812 18 262143 7 127 11 2047 20 1048575
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_7 (Nat.sub p 224)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x7db49fb2920316fe5ae7a23ff446fe84efd4ae7a133f26c3e4584062bf7b56ef27202d6fa63574b66eb2cdd24e7a41d00b4be14dfcb5f394b870a67e32c9c25af84b1ef366df2cdbc4e405a1ee359c58db9ed7f62366c35ccf6b79ed5f55ae69c64d36b99ed4f41ad68356cf0758ad8715a5e3d7cca8ab9412b1e3863b7cc76c98ad0f14b080a57be8cd7cdaf06355f349bf2cd7c5240527dad6ab56d770daee1b3dc366b56a36c59ad4a880a47abad75759eadb355b56acad75c5f2b2b3d6166ab272028fea22dd4453012b74cd665236ce35fa28d944d7271adce3579f6b93b19275ae4e353946c328d2e56be4c455958e12adf2549c4a343012af24d2404a7c646b8c4d51899a30b34614e0129714d4404a3c0c6b856d70ad8e15b0c0966838d50253a0497009437f6ac024fdf4aaadd6b7b494f11c1e0bebc17c5baceb65a9d6bead9676c8dee55f1b235b64676f8d8db5d1b5a4364635b2ccd51c1973b32d7666af8cd19194bb2d95f5b2b4bb9e976bd304705daecbd5a174bb2d9575b2ac024cd662ca7d6b578e29f59d563327c6b52af4a51d93e2da84764f8a6024ad34251445b4b4a89490525a4144534749c50d6914251bc5a378a4851a0dd2f9fb6c3f4b86e96cf22c1e450374ae74970e1b21c25c374a650d08a5279935d324ac640a8a525982492948e5c970a9aa9624e2a6a8548f8a521943400124e0516c95b081457236ac04d6c7e351035a1f06804d2c71b30e1380268634d6436368b836170681ad84541a06b4b0faf8241103e3807b7c0f6c81ad0c34b0012570b2900493c25a881247076ac048fc08a581143032ac044cc04090003f 8 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 fullMask g_39 ep_39 253 bds_39 (dagTraceF fullMask rootStock 10 f_39) (cur_39 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 253 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 253 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 253 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 253 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := nj_39_7
theorem lb_39 : LowerBin fullMask rootStock g_39 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def wg : List Gate := [⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 4008224768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241856 * 2 ^ 32 + 4008224768)) (12 - 1) := by
  rw [show canon fullMask (4008241856 * 2 ^ 32 + 4008224768) = g_39 by decide]
  exact lb_39

end PEqualNP.Outside.L_meta_86077

theorem PEqualNP.Outside.L_meta_86077 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 4008224768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 4008224768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86077.table2_from_lowerBin (4008241856 * 2 ^ 32 + 4008224768) 12 PEqualNP.Outside.L_meta_86077.root_lb PEqualNP.Outside.L_meta_86077.wg 17 rfl PEqualNP.Outside.L_meta_86077.wfits PEqualNP.Outside.L_meta_86077.weval
