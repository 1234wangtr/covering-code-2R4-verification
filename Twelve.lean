import Std

/-! Binary covering at length 2r + 4. `Binary.twelve_exact` uses four
    finite decisions: the 6-cube, widths 9 and 11, and width 13. -/
namespace Binary

def dist : List Bool → List Bool → Nat
  | a :: xs, b :: ys => (if a = b then 0 else 1) + dist xs ys
  | _, _ => 0

def Covers (n r k : Nat) (C : Fin k → List Bool) : Prop :=
  (∀ i, (C i).length = n) ∧
  ∀ y : List Bool, y.length = n → ∃ i, dist y (C i) ≤ r

def Possible (n r k : Nat) : Prop := ∃ C, Covers n r k C

def wt : List Bool → Nat
  | [] => 0
  | b :: xs => (if b then 1 else 0) + wt xs

/-- The mask has one bit per column. Keep the positions marked with `b`
    in their original order. Every use below has equal input lengths. -/
def keep (b : Bool) : List Bool → List Bool → List Bool
  | s :: ss, x :: xs => if s = b then x :: keep b ss xs else keep b ss xs
  | _, _ => []

/-- On each selection of j columns, one of the two parity classes
    is within distance d of the projected rows. -/
def Projection {k : Nat} (n j d : Nat) (C : Fin k → List Bool) : Prop :=
  ∀ s : List Bool, s.length = n → wt s = j →
  ∃ b : Nat, b < 2 ∧ ∀ x : List Bool, x.length = j → wt x % 2 = b →
    ∃ i, dist x (keep true s (C i)) ≤ d

def Has13 : Prop :=
  ∃ C : Fin 11 → List Bool, (∀ i, (C i).length = 13) ∧
    Projection 13 3 0 C ∧ Projection 13 5 1 C

private theorem distance_parity (x y : List Bool) (h : x.length = y.length) :
    dist x y % 2 = (wt x + wt y) % 2 := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [dist, wt]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hi := ih ys (by simpa using h)
      cases a <;> cases b <;> simp [wt, dist] <;> omega

/-- Put the parity coordinate first. This is a fixed coordinate ordering. -/
def extend (c : List Bool) : List Bool := decide (wt c % 2 = 1) :: c

private theorem extended_even (c : List Bool) : wt (extend c) % 2 = 0 := by
  simp only [extend, wt, decide_eq_true_eq]
  split <;> omega

theorem extended_cover {n r k : Nat} {C : Fin k → List Bool} (hc : Covers n r k C)
    (y : List Bool) (hy : y.length = n + 1) (hp : wt y % 2 = r % 2) :
    ∃ i, dist y (extend (C i)) ≤ r := by
  cases y with
  | nil => simp at hy
  | cons a ys =>
    obtain ⟨i, hi⟩ := hc.2 ys (by simpa using hy)
    refine ⟨i, ?_⟩
    have he := extended_even (C i)
    have hd := distance_parity (a :: ys) (extend (C i)) (by simp [hy, extend, hc.1 i])
    have hu : dist (a :: ys) (extend (C i)) ≤ r + 1 := by
      simp only [extend, dist]
      split <;> omega
    omega

private theorem weight_le_length (s : List Bool) : wt s ≤ s.length := by
  induction s with
  | nil => simp [wt]
  | cons a ss ih => cases a <;> simp [wt] <;> omega

private theorem omitted_length (s c : List Bool) (h : c.length = s.length) :
    (keep false s c).length + wt s = s.length := by
  induction s generalizing c with
  | nil => simp [keep, wt]
  | cons a ss ih =>
    cases c with
    | nil => simp at h
    | cons b cs =>
      have hi := ih cs (by simpa using h)
      cases a <;> simp [keep, wt] <;> omega

/-- Interleave the chosen target x and its outside target z.
    The same y works against every row. -/
private theorem interleave (s x z : List Bool)
    (hx : x.length = wt s) (hz : z.length + wt s = s.length) :
    ∃ y : List Bool, y.length = s.length ∧ wt y = wt x + wt z ∧
      ∀ c : List Bool, c.length = s.length →
        dist y c = dist x (keep true s c) + dist z (keep false s c) := by
  induction s generalizing x z with
  | nil =>
    simp [wt] at hx hz
    subst x
    subst z
    exact ⟨[], rfl, rfl, fun _ _ => rfl⟩
  | cons a ss ih =>
    cases a with
    | false =>
      simp [wt] at hx hz
      cases z with
      | nil => have := weight_le_length ss; simp at hz; omega
      | cons u us =>
        obtain ⟨y, hy, hw, hd⟩ := ih x us hx (by simp at hz; omega)
        refine ⟨u :: y, by simp [hy], by simp only [wt, hw]; omega, ?_⟩
        intro c hc
        cases c with
        | nil => simp at hc
        | cons b cs =>
          have hi := hd cs (by simpa using hc)
          simp [keep, dist, hi]
          omega
    | true =>
      simp [wt] at hx hz
      cases x with
      | nil => simp at hx; omega
      | cons u us =>
        obtain ⟨y, hy, hw, hd⟩ := ih us z (by simp at hx; omega) (by omega)
        refine ⟨u :: y, by simp [hy], by simp only [wt, hw]; omega, ?_⟩
        intro c hc
        cases c with
        | nil => simp at hc
        | cons b cs =>
          have hi := hd cs (by simpa using hc)
          simp [keep, dist, hi]
          omega

/-- A shorter-radius obstruction forces a parity class on each odd projection. -/
theorem project {r k l : Nat} {C : Fin k → List Bool}
    (hc : Covers (2*r+4) r k C) (hl : 1 ≤ l) (hlr : l ≤ r)
    (short : ¬ Possible (2*(r-l)+4) (r-l) k) :
    Projection (2*r+5) (2*l+1) (l-1) (fun i => extend (C i)) := by
  intro s hs hw
  let D := fun i => keep false s (extend (C i))
  have len (i) : (extend (C i)).length = s.length := by simp [extend, hc.1 i, hs]
  have hD (i) : (D i).length = 2*(r-l)+4 := by
    have h := omitted_length s (extend (C i)) (len i)
    unfold D
    omega
  have fail : ¬ ∀ z : List Bool, z.length = 2*(r-l)+4 →
      ∃ i, dist z (D i) ≤ r-l := fun h => short ⟨D, hD, h⟩
  obtain ⟨z, hz⟩ := Classical.not_forall.mp fail
  have hlen : z.length = 2*(r-l)+4 := Classical.byContradiction fun h =>
    hz fun h' => False.elim (h h')
  refine ⟨(r + wt z) % 2, by omega, ?_⟩
  intro x hx hp
  obtain ⟨y, hy, hw', hd⟩ := interleave s x z (by omega) (by omega)
  obtain ⟨i, hi⟩ := extended_cover hc y (by omega) (by omega)
  rw [hd _ (len i)] at hi
  have ho : ¬ dist z (keep false s (extend (C i))) ≤ r-l :=
    fun he => hz fun _ => ⟨i, he⟩
  refine ⟨i, ?_⟩
  change dist x (keep true s (extend (C i))) ≤ l-1
  omega

private theorem pad_weight (s : List Bool) (d : Nat) :
    wt (s ++ List.replicate d false) = wt s := by
  induction s with
  | nil =>
    simp only [List.nil_append, wt]
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, wt, ih]
  | cons a ss ih => simp only [List.cons_append, wt, ih]

private theorem pad_keep (s : List Bool) (d : Nat) (c : List Bool) :
    keep true (s ++ List.replicate d false) c = keep true s (c.take s.length) := by
  induction s generalizing c with
  | nil =>
    simp only [List.nil_append, keep]
    induction d generalizing c with
    | zero => rfl
    | succ d ih =>
      cases c with
      | nil => simp [List.replicate_succ, keep]
      | cons b cs => simp [List.replicate_succ, keep, ih]
  | cons a ss ih =>
    cases c with
    | nil => simp [keep]
    | cons b cs => simp [keep, ih]

/-- Keeping the first m columns preserves every projection condition. -/
theorem projection_take {n j d k m : Nat} {C : Fin k → List Bool}
    (h : Projection n j d C) (hm : m ≤ n) :
    Projection m j d (fun i => (C i).take m) := by
  intro s hs hw
  obtain ⟨b, hb, hcov⟩ := h (s ++ List.replicate (n-m) false)
      (by simp [hs]; omega) (by rw [pad_weight, hw])
  refine ⟨b, hb, ?_⟩
  intro x hx hp
  obtain ⟨i, hi⟩ := hcov x hx hp
  rw [pad_keep, hs] at hi
  exact ⟨i, hi⟩

/-- A short extended cover: all rows are even and all targets of parity
    r modulo two are covered. P3 and P5 may choose their parities separately. -/
def HasShort (r : Nat) : Prop :=
  ∃ C : Fin 11 → List Bool, (∀ i, (C i).length = 2*r+5) ∧
    (∀ i, wt (C i) % 2 = 0) ∧ Projection (2*r+5) 3 0 C ∧
    Projection (2*r+5) 5 1 C ∧
    (∀ y : List Bool, y.length = 2*r+5 → wt y % 2 = r % 2 → ∃ i, dist y (C i) ≤ r)

theorem short_of_possible {r : Nat} (hr : 2 ≤ r)
    (h1 : ¬ Possible (2*(r-1)+4) (r-1) 11)
    (h2 : ¬ Possible (2*(r-2)+4) (r-2) 11)
    (h : Possible (2*r+4) r 11) : HasShort r := by
  obtain ⟨C, hc⟩ := h
  refine ⟨fun i => extend (C i), ?_, fun i => extended_even (C i),
      project (l := 1) hc (by decide) (by omega) h1,
      project (l := 2) hc (by decide) hr h2, ?_⟩
  · intro i
    simp [extend, hc.1 i]
  · intro y hy hp
    exact extended_cover hc y hy hp

theorem thirteen_of_short {r : Nat} (hr : 4 ≤ r) (h : HasShort r) : Has13 := by
  obtain ⟨C, len, _, p3, p5, _⟩ := h
  refine ⟨fun i => (C i).take 13, ?_, projection_take p3 (by omega),
      projection_take p5 (by omega)⟩
  intro i
  simp [List.length_take, len, Nat.min_eq_left (show 13 ≤ 2*r+5 by omega)]

/-- Strong induction starts from the three known short radii.
    An 11-row cover at any later radius would produce the forbidden array. -/
theorem lower
    (small : ∀ r : Nat, 1 ≤ r → r ≤ 3 → ¬ Possible (2*r+4) r 11)
    (obstruction : ¬ Has13) (r : Nat) (hr : 1 ≤ r) :
    ¬ Possible (2*r+4) r 11 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hs : r ≤ 3
    · exact small r hr hs
    intro h
    apply obstruction
    apply thirteen_of_short (r := r) (by omega)
    exact short_of_possible (by omega)
      (ih (r-1) (by omega) (by omega)) (ih (r-2) (by omega) (by omega)) h

/-- The executable checks at radii two and three work on extended arrays.
    Neither direct short-radius lower bound is assumed at these two radii. -/
theorem lowerByChecks
    (h0 : ¬ Possible 4 0 11) (h1 : ¬ Possible 6 1 11)
    (h2 : ¬ HasShort 2) (h3 : ¬ HasShort 3) (h13 : ¬ Has13)
    (r : Nat) (hr : 1 ≤ r) : ¬ Possible (2*r+4) r 11 := by
  have two : ¬ Possible 8 2 11 :=
    fun h => h2 (short_of_possible (r := 2) (by decide) h1 h0 h)
  have three : ¬ Possible 10 3 11 :=
    fun h => h3 (short_of_possible (r := 3) (by decide) two h1 h)
  apply lower _ h13 r hr
  intro s hs ht
  have cases' : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases cases' with h | h | h
  · subst s; exact h1
  · subst s; exact two
  · subst s; exact three

/-!
A self-complementary twelve-word cover in dimension 2R+4.
The first five bits come in two lists, A and its bitwise complement.
For every five-bit target there are prefixes, one from each list,
whose distances sum to at most two. The respective constant tails
of length 2R-1 then make the full distance sum at most 2R+1.
-/

private def upperSeed : Fin 6 → List Bool
  | 0 => [false, false, false, false, false]
  | 1 => [false, false, false, true,  true]
  | 2 => [false, false, true,  false, true]
  | 3 => [false, true,  true,  true,  false]
  | 4 => [true,  false, true,  true,  false]
  | 5 => [true,  true,  false, false, true]

private theorem upperSeedLength : ∀ i, (upperSeed i).length = 5 := by decide

private theorem upperFive (xs : List Bool) (len : xs.length = 5) :
    ∃ i j : Fin 6, dist xs (upperSeed i) +
      dist xs ((upperSeed j).map Bool.not) ≤ 2 := by
  match xs with
  | [a, b, c, d, e] =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at len
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at len

private theorem upperAppend (xs ys us vs : List Bool) (h : xs.length = ys.length) :
    dist (xs ++ us) (ys ++ vs) = dist xs ys + dist us vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [dist]
    | cons => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, dist, ih ys h, Nat.add_assoc]

private theorem upperTails (xs : List Bool) :
    dist xs (List.replicate xs.length false) +
    dist xs (List.replicate xs.length true) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [List.replicate_succ, dist] <;> omega

/-- Explicit twelve words, with the second six complementing the first six. -/
def upperCode (R : Nat) (i : Fin 12) : List Bool :=
  if h : i.val < 6 then
    upperSeed ⟨i.val, h⟩ ++ List.replicate (2 * R - 1) false
  else
    (upperSeed ⟨i.val - 6, by omega⟩).map Bool.not ++ List.replicate (2 * R - 1) true

/-- Even the five-bit prefixes distinguish the twelve rows. -/
theorem upperCode_injective (R : Nat) : Function.Injective (upperCode R) := by
  have takeFive (xs zs : List Bool) (h : xs.length = 5) :
      (xs ++ zs).take 5 = xs := by
    rw [← h, List.take_left]
  have initial (i : Fin 12) : (upperCode R i).take 5 = upperCode 0 i := by
    unfold upperCode
    split <;> simp only [Nat.mul_zero, Nat.zero_sub, List.replicate_zero, List.append_nil]
    · exact takeFive _ _ (upperSeedLength _)
    · exact takeFive _ _ (by rw [List.length_map, upperSeedLength])
  have separate : ∀ i j : Fin 12, upperCode 0 i = upperCode 0 j → i = j := by decide
  intro i j h
  apply separate
  rw [← initial, ← initial, h]

theorem upperCode_covers (R : Nat) (hr : 1 ≤ R) :
    Covers (2 * R + 4) R 12 (upperCode R) := by
  constructor
  · intro i
    unfold upperCode
    split <;> simp only [List.length_append, List.length_map, upperSeedLength,
                         List.length_replicate] <;> omega
  · intro y hy
    let xs := y.take 5
    let zs := y.drop 5
    have hx : xs.length = 5 := by simp only [xs, List.length_take, hy]; omega
    have hz : zs.length = 2 * R - 1 := by simp only [zs, List.length_drop, hy]; omega
    have eq : y = xs ++ zs := (List.take_append_drop 5 y).symm
    obtain ⟨i, j, head⟩ := upperFive xs hx
    have tail := upperTails zs
    rw [hz] at tail
    have lo : upperCode R (Fin.castAdd 6 i) =
        upperSeed i ++ List.replicate (2 * R - 1) false := by
      simp [upperCode, i.isLt]
    have hi : upperCode R (Fin.natAdd 6 j) =
        (upperSeed j).map Bool.not ++ List.replicate (2 * R - 1) true := by
      simp [upperCode, Nat.not_lt_of_ge (Nat.le_add_left 6 j.val)]
    have combined :
        dist y (upperCode R (Fin.castAdd 6 i)) +
        dist y (upperCode R (Fin.natAdd 6 j)) ≤ 2 * R + 1 := by
      rw [eq, lo, hi, upperAppend xs (upperSeed i) _ _ (by rw [hx, upperSeedLength]),
          upperAppend xs ((upperSeed j).map Bool.not) _ _
            (by rw [hx, List.length_map, upperSeedLength])]
      omega
    by_cases h : dist y (upperCode R (Fin.castAdd 6 i)) ≤ R
    · exact ⟨Fin.castAdd 6 i, h⟩
    · exact ⟨Fin.natAdd 6 j, by omega⟩

theorem twelve_upper (R : Nat) (hr : 1 ≤ R) : Possible (2 * R + 4) R 12 :=
  ⟨upperCode R, upperCode_covers R hr⟩

private theorem zero_dist {u v : List Bool}
    (len : u.length = v.length) (zero : dist u v ≤ 0) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons a v =>
      simp only [List.length_cons] at len
      simp only [dist] at zero
      by_cases e : b = a
      · subst b
        rw [ih (v := v) (by omega) (by omega)]
      · simp [e] at zero

private theorem subset_size {α : Type} [DecidableEq α] (xs ys : List α)
    (nd : xs.Nodup) (incl : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have p := List.nodup_cons.mp nd
    have hx := incl x (by simp)
    have ha := ih (ys.erase x) p.2 (by
      intro y hy
      have hne : y ≠ x := by rintro rfl; exact p.1 hy
      exact (List.mem_erase_of_ne hne).mpr (incl y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at ha
    cases ys with
    | nil => simp at hx
    | cons a as' => simp only [List.length_cons] at ha ⊢; omega

private def cube4 := [[false,false,false,false],
  [false,false,false,true],
  [false,false,true,false],
  [false,false,true,true],
  [false,true,false,false],
  [false,true,false,true],
  [false,true,true,false],
  [false,true,true,true],
  [true,false,false,false],
  [true,false,false,true],
  [true,false,true,false],
  [true,false,true,true],
  [true,true,false,false],
  [true,true,false,true],
  [true,true,true,false],
  [true,true,true,true]]

theorem zero_radius : ¬ Possible 4 0 11 := by
  rintro ⟨C, h⟩
  have all4 : ∀ y ∈ cube4, List.length y = 4 := by decide
  have size := subset_size cube4 (List.ofFn C) (by decide) (by
    intro y hy
    obtain ⟨i, hi⟩ := h.2 y (all4 y hy)
    exact List.mem_ofFn.mpr ⟨i, (zero_dist ((all4 y hy).trans (h.1 i).symm) hi).symm⟩)
  rw [List.length_ofFn] at size
  exact (by decide : ¬ cube4.length ≤ 11) size

/-- Repeating a row pads a nonempty cover to a larger array. -/
theorem pad_possible {n r k l : Nat} (hk : k ≤ l) (h : Possible n r k) :
    Possible n r l := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨i, _⟩ := hC.2 (List.replicate n false) (by simp)
  let back (j : Fin l) : Fin k := if hj : j.val < k then ⟨j.val,hj⟩ else i
  refine ⟨fun j => C (back j), fun _ => hC.1 _, ?_⟩
  intro y hy
  obtain ⟨j, hj⟩ := hC.2 y hy
  refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩, ?_⟩
  simpa only [back, dif_pos j.isLt] using hj

/-- The four finite decisions are made by verify.cpp. They are parameters,
    never added to the environment as axioms. -/
theorem twelve_exact
    (q6 : ¬ Possible 6 1 11) (q9 : ¬ HasShort 2)
    (q11 : ¬ HasShort 3) (q13 : ¬ Has13)
    (r : Nat) (hr : 1 ≤ r) :
    ∀ k : Nat, Possible (2*r+4) r k ↔ 12 ≤ k := by
  intro k
  constructor
  · intro h
    apply Classical.byContradiction
    intro hlt
    exact (lowerByChecks zero_radius q6 q9 q11 q13 r hr) (pad_possible (by omega) h)
  · intro h
    exact pad_possible h (twelve_upper r hr)

end Binary

#print axioms Binary.twelve_upper
#print axioms Binary.zero_radius
#print axioms Binary.twelve_exact
