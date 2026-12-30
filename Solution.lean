module

public import Std

@[expose] public section


/-!
# Two counterexamples to Zhang's Conjecture 1
Daniel Cahill · 28 December 2026 · Lean 4.19.0
Jiheng Zhang, https://arxiv.org/html/2611.01282v1 (Definition 1 and Conjecture 1).
Ported to Lean 4.37.1 for use with Lake.
The final audit checks the two-witness bound.

AI-assisted mathematical development, proof implementation and writing under
Daniel Cahill's direction. Generic integer and tree lemmas are reused from
Cahill's Klein development. All witness and tree data here are for Zhang.
-/
set_option Elab.async false

/- Covering/Basic.lean -/
/-! Finite systems of integer progressions. A row is (modulus, residue).
Lists give finite enumerations. No condition refers to the order of the rows. -/

namespace Covering

abbrev Row := Nat × Int
abbrev System := List Row

/-- Membership of x in the progression r + dℤ. Residues can be arbitrary integers. -/
def Congruent (d : Nat) (x r : Int) : Prop := (d : Int) ∣ x - r

theorem congruent_iff_progression {d : Nat} {x r : Int} :
    Congruent d x r ↔ ∃ k : Int, x = r + (d : Int) * k := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← hk, Int.add_comm, Int.sub_add_cancel]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, Int.add_comm, Int.add_sub_cancel]

theorem congruent_iff_emod {d : Nat} {x r : Int} :
    Congruent d x r ↔ x % (d : Int) = r % (d : Int) :=
  Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

def Hits (s : System) (x : Int) : Prop :=
  ∃ c ∈ s, Congruent c.1 x c.2

def Covers (s : System) : Prop := ∀ x : Int, Hits s x

def DistinctCover (s : System) : Prop :=
  (∀ c ∈ s, 0 < c.1) ∧ (s.map Prod.fst).Nodup ∧ Covers s

/-- Both bounds require attainment. In particular neither holds for the empty list. -/
def Minimum (s : System) (m : Nat) : Prop :=
  m ∈ s.map Prod.fst ∧ ∀ c ∈ s, m ≤ c.1

def Maximum (s : System) (m : Nat) : Prop :=
  m ∈ s.map Prod.fst ∧ ∀ c ∈ s, c.1 ≤ m

/-- Each row has an integer covered by that row alone. -/
def HasPrivatePoints (s : System) : Prop :=
  ∀ c ∈ s, ∃ x : Int, Congruent c.1 x c.2 ∧
    ∀ a ∈ s, Congruent a.1 x a.2 → a = c

/-- Any subfamily omitting a row fails, with no restriction on the ordering. -/
def Irredundant (s : System) : Prop :=
  ∀ t : System, (∀ a ∈ t, a ∈ s) → (∃ c ∈ s, c ∉ t) → ¬ Covers t

theorem private_implies_irredundant {s : System} (h : HasPrivatePoints s) :
    Irredundant s := by
  rintro t sub ⟨c, hc, missing⟩ cov
  obtain ⟨x, _, unique⟩ := h c hc
  obtain ⟨a, ha, hit⟩ := cov x
  exact missing ((unique a (sub a ha) hit) ▸ ha)

/-- A class at modulus q lies inside a class at d by transitivity of divisibility. -/
theorem leaf_contained {q d : Nat} {x b r : Int}
    (hd : d ∣ q) (hb : Congruent d b r) (hx : Congruent q x b) :
    Congruent d x r := by
  have h₁ : (d : Int) ∣ x - b := Int.dvd_trans (Int.ofNat_dvd.mpr hd) hx
  have h₂ : (d : Int) ∣ (x - b) + (b - r) := Int.dvd_add h₁ hb
  rw [← Int.add_sub_assoc, Int.sub_add_cancel] at h₂
  exact h₂

end Covering

/- Covering/Partition.lean -/
/-! Child j is the class b + q j modulo q p. Euclidean division of the
possibly negative coefficient of q selects the unique child. -/
namespace Covering

def Child (q : Nat) (b : Int) (p j : Nat) (x : Int) : Prop :=
  Congruent (q * p) x (b + (q : Int) * (j : Int))

theorem child_iff {q p j : Nat} {b x : Int} :
    Child q b p j x ↔
      ∃ k : Int, x = b + (q : Int) * ((j : Int) + (p : Int) * k) := by
  unfold Child
  rw [congruent_iff_progression]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc]

theorem child_subset {q p j : Nat} {b x : Int}
    (h : Child q b p j x) : Congruent q x b := by
  obtain ⟨k, hk⟩ := child_iff.mp h
  exact congruent_iff_progression.mpr ⟨_, hk⟩

/-- A child containing x fixes the remainder of any parent coefficient. -/
theorem child_index {q p j : Nat} {b x t : Int}
    (hq : 0 < q) (ht : x = b + (q : Int) * t)
    (hj : j < p) (h : Child q b p j x) : t % (p : Int) = (j : Int) := by
  obtain ⟨k, hk⟩ := child_iff.mp h
  have coeff := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.natCast_pos.mpr hq))
    (Int.add_left_cancel (ht.symm.trans hk))
  rw [coeff, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.ofNat_nonneg _) (Int.ofNat_lt.mpr hj)]

theorem children_disjoint {q p j k : Nat} {b x : Int}
    (hq : 0 < q) (hj : j < p) (hk : k < p)
    (left : Child q b p j x) (right : Child q b p k x) : j = k := by
  obtain ⟨t, ht⟩ := congruent_iff_progression.mp (child_subset left)
  exact Int.ofNat_inj.mp ((child_index hq ht hj left).symm.trans (child_index hq ht hk right))

/-- This is a disjoint partition, with exactly one index for each parent point.
The statement quantifies over Int, including coefficients and points below zero. -/
theorem partition_iff {q p : Nat} {b x : Int} (hq : 0 < q) (hp : 0 < p) :
    Congruent q x b ↔
      ∃ j : Nat, j < p ∧ Child q b p j x ∧
        ∀ k : Nat, k < p → Child q b p k x → k = j := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := congruent_iff_progression.mp hx
    have pos := Int.natCast_pos.mpr hp
    let j := (t % (p : Int)).toNat
    have cast : (j : Int) = t % (p : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg t (Int.ne_of_gt pos))
    have hj : j < p := Int.ofNat_lt.mp (cast ▸ Int.emod_lt_of_pos t pos)
    have child : Child q b p j x := by
      apply child_iff.mpr
      refine ⟨t / (p : Int), ?_⟩
      rw [cast, Int.emod_add_mul_ediv]
      exact ht
    exact ⟨j, hj, child, fun _ hk hc => children_disjoint hq hk hj hc child⟩
  · rintro ⟨_, _, hc, _⟩
    exact child_subset hc

end Covering

/- Covering/Tree.lean -/
/-! A small reflected certificate checker. Even the parent labels stored in
the data are checked against the class derived from the path from the root. -/
namespace Covering

inductive Tree where
  | leaf (d : Nat) (r : Int)
  | split (q : Nat) (b : Int) (p : Nat) (children : List Tree)

namespace Tree

mutual
  /-- Count actual internal vertices and leaves, including all subtrees. -/
  def counts : Tree → Nat × Nat
    | .leaf _ _ => (0, 1)
    | .split _ _ _ cs =>
      let n := forestCounts cs
      (n.1 + 1, n.2)

  def forestCounts : List Tree → Nat × Nat
    | [] => (0, 0)
    | t :: ts =>
      let m := counts t
      let n := forestCounts ts
      (m.1 + n.1, m.2 + n.2)
end

/-- Check each natural index strictly below the bound. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allBelow n f && f n

theorem allBelow_sound {n : Nat} {f : Nat → Bool} (h : allBelow n f = true) :
    ∀ j, j < n → f j = true := by
  induction n with
  | zero => exact fun _ hj => (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    have pair := (Bool.and_eq_true _ _).mp h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | eq
    · exact ih pair.1 j lt
    · exact eq.symm ▸ pair.2

/-- Structural row lookup compares the full pair by decidable equality. -/
def listed (c : Row) : System → Bool
  | [] => false
  | a :: tail => decide (c = a) || listed c tail

theorem listed_sound {c : Row} {s : System} (h : listed c s = true) : c ∈ s := by
  induction s with
  | nil => contradiction
  | cons a t ih =>
    rcases (Bool.or_eq_true _ _).mp h with yes | rest
    · exact List.mem_cons.mpr (.inl (of_decide_eq_true yes))
    · exact List.mem_cons_of_mem _ (ih rest)

/-- Fail closed on insufficient depth, a missing child, a false label, or a leaf
that is not a listed row containing the entire current progression. -/
def check (s : System) : Nat → Nat → Int → Tree → Bool
  | 0, _, _, _ => false
  | _ + 1, q, b, .leaf d r =>
    listed (d, r) s && decide (d ∣ q) && decide ((d : Int) ∣ b - r)
  | fuel + 1, q, b, .split m a p cs =>
    decide (m = q) && decide (a = b) && decide (2 ≤ p) && decide (cs.length = p) &&
      allBelow p fun j =>
        match cs[j]? with
        | none => false
        | some t => check s fuel (q * p) (b + (q : Int) * (j : Int)) t

/-- Soundness for any finite list of rows, including arbitrary integer labels.
No assumptions about a particular witness, the LCM or a search algorithm. -/
theorem sound {s : System} {fuel q : Nat} {b : Int} {t : Tree}
    (hq : 0 < q) (ok : check s fuel q b t = true) :
    ∀ x : Int, Congruent q x b → Hits s x := by
  induction fuel generalizing q b t with
  | zero => simp [check] at ok
  | succ f ih =>
    intro x hx
    cases t with
    | leaf d r =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ⟨(d, r), listed_sound ok.1.1, leaf_contained ok.1.2 ok.2 hx⟩
    | split m a p cs =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨_, _⟩, hp⟩, len⟩, tests⟩ := ok
      have pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp
      obtain ⟨j, hj, child, _⟩ := (partition_iff hq pos).mp hx
      have inBounds : j < cs.length := len.symm ▸ hj
      have sub := allBelow_sound tests j hj
      rw [List.getElem?_eq_getElem inBounds] at sub
      exact ih (t := cs[j]) (b := b + (q : Int) * (j : Int))
        (Nat.mul_pos hq pos) sub x child

/-- Every integer belongs to the root class 0 mod 1. -/
theorem root_covers {s : System} {fuel : Nat} {t : Tree}
    (ok : check s fuel 1 0 t = true) : Covers s :=
  fun x => sound (by decide : 0 < 1) ok x (Int.one_dvd _)

end Tree
end Covering

/- Covering/Period.lean -/
/-!
The common periods below preserve every individual row's membership, even for
negative inputs. The union of a cover, by contrast, has least positive period 1.
-/

namespace Covering

/-- Least common multiple of the listed moduli, with empty LCM equal to 1. -/
def moduliLCM : List (Nat × Int) → Nat
  | [] => 1
  | c :: tail => Nat.lcm c.1 (moduliLCM tail)

/-- Universal divisibility property of the computed LCM. -/
theorem moduliLCM_dvd_iff (S : List (Nat × Int)) (p : Nat) :
    moduliLCM S ∣ p ↔ ∀ c ∈ S, c.1 ∣ p := by
  induction S with
  | nil =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ => Nat.one_dvd p⟩
  | cons a S ih =>
    change Nat.lcm a.1 (moduliLCM S) ∣ p ↔ _
    constructor
    · intro h c hc
      rcases List.mem_cons.mp hc with hca | hs
      · exact hca.symm ▸ Nat.dvd_trans (Nat.dvd_lcm_left a.1 (moduliLCM S)) h
      · exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_right a.1 (moduliLCM S)) h) c hs
    · intro h
      exact Nat.lcm_dvd (h a (List.mem_cons_self ..))
        (ih.mpr fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- The shift p preserves membership in *each* class of S at every integer. -/
def CommonPeriod (S : List (Nat × Int)) (p : Nat) : Prop :=
  ∀ c ∈ S, ∀ x : Int, ((c.1 : Int) ∣ x - c.2 ↔ (c.1 : Int) ∣ x + (p : Int) - c.2)

/-- A shift preserves a class precisely when it is a multiple of that modulus.
For necessity one may test the representative itself. -/
theorem commonPeriod_iff (S : List (Nat × Int)) (p : Nat) :
    CommonPeriod S p ↔ moduliLCM S ∣ p := by
  apply Iff.trans _ (moduliLCM_dvd_iff S p).symm
  constructor
  · intro h c hc
    have self : (c.1 : Int) ∣ c.2 - c.2 := by
      rw [Int.sub_self]
      exact Int.dvd_zero _
    have shift := (h c hc c.2).mp self
    rw [Int.add_comm c.2, Int.add_sub_cancel] at shift
    exact Int.ofNat_dvd.mp shift
  · intro h c hc x
    have hp : (c.1 : Int) ∣ (p : Int) := Int.ofNat_dvd.mpr (h c hc)
    rw [Int.add_comm x, Int.add_sub_assoc]
    constructor
    · exact fun hx => Int.dvd_add hp hx
    · intro hshift
      have hh := Int.dvd_sub hshift hp
      rw [Int.add_comm (p : Int), Int.add_sub_cancel] at hh
      exact hh

/-- An explicit positive LCM is the least positive period of all rows jointly. -/
theorem least_common_period (S : List (Nat × Int)) {L : Nat}
    (eq : moduliLCM S = L) (pos : 0 < L) :
    0 < L ∧ CommonPeriod S L ∧ ∀ p : Nat, 0 < p → CommonPeriod S p → L ≤ p := by
  subst L
  exact ⟨pos, (commonPeriod_iff S _).mpr (Nat.dvd_refl _),
    fun p hp h => Nat.le_of_dvd hp ((commonPeriod_iff S p).mp h)⟩

end Covering

/- Covering/Points.lean -/
/-! Private-point certificates matched position for position against the class list.
Every candidate is checked against the *entire* system, including earlier rows. -/

namespace Covering

/-- All rows containing x must equal its proposed owner. -/
def checkOwner (c : Row) (x : Int) : System → Bool
  | [] => true
  | a :: tail => decide (((a.1 : Int) ∣ x - a.2) → a = c) && checkOwner c x tail

/-- The suffix and the point list must end simultaneously. -/
def checkPointsAux (s : System) : System → List Int → Bool
  | [], [] => true
  | c :: tail, x :: xs =>
    decide ((c.1 : Int) ∣ x - c.2) && checkOwner c x s && checkPointsAux s tail xs
  | _, _ => false

def checkPrivatePoints (s : System) (xs : List Int) : Bool := checkPointsAux s s xs

-- Elementary case analysis needs no principle of extensionality.
private theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

theorem checkOwner_sound {c : Row} {x : Int} {s : System}
    (h : checkOwner c x s = true) : ∀ a ∈ s, Congruent a.1 x a.2 → a = c := by
  unfold Congruent
  intro a ha
  induction ha with
  | head => exact of_decide_eq_true (both h).1
  | tail _ _ ih => exact ih (both h).2

theorem checkPointsAux_sound {s t : System} {xs : List Int}
    (h : checkPointsAux s t xs = true) (c : Row) (hc : c ∈ t) :
    ∃ x : Int, Congruent c.1 x c.2 ∧ ∀ a ∈ s, Congruent a.1 x a.2 → a = c := by
  unfold Congruent
  induction hc generalizing xs with
  | head =>
    cases xs with
    | nil => contradiction
    | cons x _ =>
      have pair := both (both h).1
      exact ⟨x, of_decide_eq_true pair.1, checkOwner_sound pair.2⟩
  | tail _ _ ih =>
    cases xs with
    | nil => contradiction
    | cons _ rest => exact ih (xs := rest) (both h).2

theorem checkPrivatePoints_sound {s : System} {xs : List Int}
    (h : checkPrivatePoints s xs = true) : HasPrivatePoints s :=
  checkPointsAux_sound (s := s) (t := s) (xs := xs) h

/-- Join consecutive blocks, each checked against the same whole system. -/
theorem appendCheck {s t u : System} {xs ys : List Int}
    (h : checkPointsAux s t xs = true) (g : checkPointsAux s u ys = true) :
    checkPointsAux s (t ++ u) (xs ++ ys) = true := by
  induction t generalizing xs with
  | nil =>
    cases xs with
    | nil => exact g
    | cons => contradiction
  | cons c tail ih =>
    cases xs with
    | nil => contradiction
    | cons x rest =>
      simp only [List.cons_append, checkPointsAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩

end Covering

/- Zhang/Data.lean -/
/-! The two complete 278-row certificates. Each row is (modulus, residue). -/
namespace Zhang
open Covering

def witnessA : System :=
  [ (11, 10),
    (12, 9),
    (14, 12),
    (15, 10),
    (16, 7),
    (18, 11),
    (20, 16),
    (21, 4),
    (22, 6),
    (24, 3),
    (25, 17),
    (27, 26),
    (28, 2),
    (30, 1),
    (32, 31),
    (33, 14),
    (35, 34),
    (36, 5),
    (40, 8),
    (42, 18),
    (44, 2),
    (45, 19),
    (48, 36),
    (50, 2),
    (54, 17),
    (55, 9),
    (56, 22),
    (60, 13),
    (63, 7),
    (66, 8),
    (70, 48),
    (72, 59),
    (75, 7),
    (77, 45),
    (80, 64),
    (84, 42),
    (88, 18),
    (90, 49),
    (96, 15),
    (99, 11),
    (100, 12),
    (105, 73),
    (108, 89),
    (110, 20),
    (112, 106),
    (120, 43),
    (126, 112),
    (132, 38),
    (135, 34),
    (140, 6),
    (144, 95),
    (150, 127),
    (154, 136),
    (160, 108),
    (165, 125),
    (168, 150),
    (175, 97),
    (176, 84),
    (180, 0),
    (189, 106),
    (198, 176),
    (200, 32),
    (210, 90),
    (216, 35),
    (220, 60),
    (224, 162),
    (225, 172),
    (231, 158),
    (240, 24),
    (252, 154),
    (264, 62),
    (270, 259),
    (275, 247),
    (280, 268),
    (288, 204),
    (297, 143),
    (300, 37),
    (308, 210),
    (315, 304),
    (330, 320),
    (336, 234),
    (350, 62),
    (352, 348),
    (360, 240),
    (378, 187),
    (385, 224),
    (396, 86),
    (400, 272),
    (420, 346),
    (432, 143),
    (440, 40),
    (450, 247),
    (462, 452),
    (480, 463),
    (495, 218),
    (504, 372),
    (525, 262),
    (528, 68),
    (540, 300),
    (550, 372),
    (560, 108),
    (594, 44),
    (600, 187),
    (616, 92),
    (630, 94),
    (660, 200),
    (672, 498),
    (675, 547),
    (693, 3),
    (700, 482),
    (720, 684),
    (756, 588),
    (770, 114),
    (792, 660),
    (800, 332),
    (825, 482),
    (840, 148),
    (864, 636),
    (880, 148),
    (900, 364),
    (924, 686),
    (945, 79),
    (990, 416),
    (1008, 738),
    (1050, 472),
    (1056, 860),
    (1080, 120),
    (1100, 524),
    (1120, 28),
    (1155, 254),
    (1188, 1142),
    (1200, 1087),
    (1232, 386),
    (1260, 904),
    (1320, 764),
    (1350, 1084),
    (1386, 822),
    (1400, 1072),
    (1440, 60),
    (1485, 1043),
    (1512, 906),
    (1540, 744),
    (1575, 772),
    (1584, 728),
    (1650, 422),
    (1680, 344),
    (1760, 684),
    (1800, 1372),
    (1848, 1772),
    (1890, 394),
    (1925, 954),
    (1980, 1868),
    (2016, 1596),
    (2079, 1101),
    (2100, 1024),
    (2160, 1644),
    (2200, 1732),
    (2310, 2174),
    (2376, 1344),
    (2400, 732),
    (2464, 1170),
    (2475, 2009),
    (2520, 1164),
    (2640, 104),
    (2700, 184),
    (2772, 948),
    (2800, 72),
    (2970, 548),
    (3024, 402),
    (3080, 1114),
    (3150, 997),
    (3168, 876),
    (3300, 2972),
    (3360, 1618),
    (3465, 2964),
    (3600, 972),
    (3696, 66),
    (3780, 1744),
    (3850, 2614),
    (3960, 1784),
    (4158, 2802),
    (4200, 1872),
    (4320, 924),
    (4400, 744),
    (4620, 1148),
    (4725, 2122),
    (4752, 1842),
    (4950, 812),
    (5040, 2548),
    (5280, 1580),
    (5400, 1572),
    (5544, 1578),
    (5600, 3228),
    (5775, 854),
    (5940, 746),
    (6048, 2604),
    (6160, 5908),
    (6300, 1444),
    (6600, 5732),
    (6930, 4214),
    (7200, 1788),
    (7392, 946),
    (7425, 4382),
    (7560, 2640),
    (7700, 672),
    (7920, 4424),
    (8316, 2424),
    (8400, 4872),
    (8800, 4044),
    (9240, 8506),
    (9450, 1447),
    (9504, 4002),
    (9900, 6032),
    (10080, 6588),
    (10395, 1290),
    (10800, 3372),
    (11088, 6114),
    (11550, 3164),
    (11880, 2640),
    (12320, 8786),
    (12600, 5748),
    (13200, 5672),
    (13860, 1904),
    (14850, 12734),
    (15120, 8220),
    (15400, 10572),
    (15840, 4988),
    (16632, 15018),
    (16800, 2962),
    (17325, 16879),
    (18480, 4306),
    (18900, 12784),
    (19800, 2732),
    (20790, 6524),
    (21600, 19068),
    (22176, 6322),
    (23100, 15704),
    (23760, 18188),
    (25200, 2172),
    (26400, 8972),
    (27720, 23468),
    (29700, 9062),
    (30240, 22764),
    (30800, 3384),
    (33264, 16530),
    (34650, 5854),
    (36960, 14386),
    (37800, 8268),
    (39600, 26104),
    (41580, 34244),
    (46200, 42604),
    (47520, 10268),
    (50400, 13308),
    (51975, 25369),
    (55440, 15394),
    (59400, 9332),
    (61600, 5804),
    (66528, 46770),
    (69300, 15304),
    (75600, 74172),
    (79200, 11084),
    (83160, 33874),
    (92400, 7784),
    (103950, 39090),
    (110880, 15548),
    (118800, 7784),
    (138600, 21604),
    (151200, 134268),
    (166320, 33420),
    (184800, 42764),
    (207900, 18300),
    (237600, 37484),
    (277200, 90904),
    (332640, 124594),
    (415800, 306034),
    (554400, 409522),
    (831600, 517260),
    (1663200, 971314) ]

def witnessB : System :=
  [ (11, 10),
    (12, 9),
    (14, 12),
    (15, 10),
    (16, 7),
    (18, 11),
    (20, 16),
    (21, 4),
    (22, 6),
    (24, 3),
    (25, 17),
    (27, 26),
    (28, 2),
    (30, 1),
    (32, 31),
    (33, 14),
    (35, 34),
    (36, 5),
    (40, 8),
    (42, 18),
    (44, 2),
    (45, 19),
    (48, 36),
    (50, 2),
    (54, 17),
    (55, 9),
    (56, 22),
    (60, 13),
    (63, 7),
    (66, 8),
    (70, 48),
    (72, 59),
    (75, 7),
    (77, 45),
    (80, 64),
    (84, 42),
    (88, 18),
    (90, 49),
    (96, 15),
    (99, 11),
    (100, 12),
    (105, 73),
    (108, 89),
    (110, 20),
    (112, 106),
    (120, 43),
    (126, 112),
    (132, 38),
    (135, 34),
    (140, 6),
    (144, 95),
    (150, 127),
    (154, 136),
    (160, 108),
    (165, 125),
    (168, 150),
    (175, 97),
    (176, 84),
    (180, 0),
    (189, 106),
    (198, 176),
    (200, 32),
    (210, 90),
    (216, 35),
    (220, 60),
    (224, 162),
    (225, 172),
    (231, 158),
    (240, 24),
    (252, 154),
    (264, 62),
    (270, 259),
    (275, 247),
    (280, 268),
    (288, 204),
    (297, 143),
    (300, 37),
    (308, 210),
    (315, 304),
    (330, 320),
    (336, 234),
    (350, 62),
    (352, 348),
    (360, 240),
    (378, 187),
    (385, 224),
    (396, 86),
    (400, 272),
    (420, 346),
    (432, 143),
    (440, 40),
    (450, 247),
    (462, 452),
    (480, 463),
    (495, 218),
    (504, 372),
    (525, 262),
    (528, 68),
    (540, 300),
    (550, 372),
    (560, 108),
    (594, 44),
    (600, 187),
    (616, 92),
    (630, 94),
    (660, 200),
    (672, 498),
    (675, 547),
    (693, 3),
    (700, 482),
    (720, 684),
    (756, 588),
    (770, 114),
    (792, 660),
    (800, 332),
    (825, 482),
    (840, 148),
    (864, 636),
    (880, 148),
    (900, 364),
    (924, 686),
    (945, 79),
    (990, 416),
    (1008, 738),
    (1050, 472),
    (1056, 860),
    (1080, 120),
    (1100, 524),
    (1120, 28),
    (1155, 254),
    (1188, 1142),
    (1200, 1087),
    (1232, 386),
    (1260, 904),
    (1320, 764),
    (1350, 1084),
    (1386, 822),
    (1400, 1072),
    (1440, 60),
    (1485, 1043),
    (1512, 906),
    (1540, 744),
    (1575, 772),
    (1584, 728),
    (1650, 422),
    (1680, 344),
    (1760, 684),
    (1800, 1372),
    (1848, 1772),
    (1890, 394),
    (1925, 954),
    (1980, 1868),
    (2016, 1596),
    (2079, 1101),
    (2100, 1024),
    (2160, 1644),
    (2200, 1732),
    (2310, 2174),
    (2376, 1344),
    (2400, 732),
    (2464, 1170),
    (2475, 2009),
    (2520, 1164),
    (2640, 104),
    (2700, 184),
    (2772, 2460),
    (2800, 72),
    (2970, 548),
    (3024, 402),
    (3080, 1394),
    (3150, 997),
    (3168, 850),
    (3300, 2972),
    (3360, 1618),
    (3465, 2964),
    (3600, 972),
    (3696, 66),
    (3780, 1744),
    (3850, 2614),
    (3960, 1784),
    (4158, 1032),
    (4200, 1872),
    (4320, 924),
    (4400, 744),
    (4620, 1148),
    (4725, 2122),
    (4752, 1842),
    (4950, 812),
    (5040, 2548),
    (5280, 1580),
    (5400, 1572),
    (5544, 1578),
    (5600, 3228),
    (5775, 854),
    (5940, 746),
    (6048, 2604),
    (6160, 5908),
    (6300, 1444),
    (6600, 5732),
    (6930, 4214),
    (7200, 1788),
    (7392, 946),
    (7425, 5309),
    (7560, 2640),
    (7700, 672),
    (7920, 4424),
    (8316, 2424),
    (8400, 4872),
    (8800, 4044),
    (9240, 8506),
    (9450, 1447),
    (9504, 3932),
    (9900, 6032),
    (10080, 6588),
    (10395, 1290),
    (10800, 3372),
    (11088, 6114),
    (11550, 3164),
    (11880, 2640),
    (12320, 8786),
    (12600, 5748),
    (13200, 5672),
    (13860, 1904),
    (14850, 9332),
    (15120, 8220),
    (15400, 10572),
    (15840, 4988),
    (16632, 15018),
    (16800, 2962),
    (17325, 16879),
    (18480, 4306),
    (18900, 12784),
    (19800, 2732),
    (20790, 13454),
    (21600, 20172),
    (22176, 6492),
    (23100, 15704),
    (23760, 9660),
    (25200, 2172),
    (26400, 8972),
    (27720, 23468),
    (29700, 9062),
    (30240, 22764),
    (30800, 4104),
    (33264, 16530),
    (34650, 5854),
    (36960, 14386),
    (37800, 6960),
    (39600, 20984),
    (41580, 6524),
    (46200, 42604),
    (47520, 10268),
    (50400, 33468),
    (51975, 17355),
    (55440, 15548),
    (59400, 48932),
    (61600, 5804),
    (66528, 39756),
    (69300, 15304),
    (75600, 13308),
    (79200, 11084),
    (83160, 18300),
    (92400, 90904),
    (103950, 90120),
    (110880, 70834),
    (118800, 7784),
    (138600, 21604),
    (151200, 114108),
    (166320, 33874),
    (184800, 42764),
    (207900, 48540),
    (237600, 37484),
    (277200, 214860),
    (332640, 306034),
    (415800, 339600),
    (554400, 6322),
    (831600, 547500),
    (1663200, 394572) ]

end Zhang

/- Zhang/Statement.lean -/
/-! Jiheng Zhang, arXiv:2611.01282v1, §§1–2.
Systems are finite lists of (modulus, residue). Neither their lengths nor
their allowable moduli are fixed when taking a minimum. -/

namespace Zhang
open Covering

/-- Definition 1 with distinct moduli. The stronger lower bound on moduli and
the canonical residue condition are included in the domain of minimization. -/
def Valid (s : System) : Prop :=
  DistinctCover s ∧ (∀ c ∈ s, 2 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < (c.1 : Int))

/-- Both the least modulus and the LCM refer to the actual entries of s. -/
def Realizes (s : System) (m L : Nat) : Prop :=
  Valid s ∧ Minimum s m ∧ moduliLCM s = L

/-- The assertion L_min(m) = L for a finite L requires attainment and a lower bound. -/
def IsLmin (m L : Nat) : Prop :=
  (∃ s, Realizes s m L) ∧ (∀ t, Valid t → Minimum t m → L ≤ moduliLCM t)

/-- The upper cut of the extended minimum. If no cover exists it is empty,
representing infinity. No choice of a minimizing list is required. -/
def LminLE (m U : Nat) : Prop :=
  ∃ s, Valid s ∧ Minimum s m ∧ moduliLCM s ≤ U

/-- Conjecture 1 in the order printed by Zhang. -/
def Conjecture1 : Prop :=
  IsLmin 8 20160 ∧ IsLmin 9 75600 ∧ IsLmin 10 302400 ∧ IsLmin 11 3326400

theorem upper_of_realizes {s : System} {m L : Nat}
    (h : Realizes s m L) : LminLE m L :=
  ⟨s, h.1, h.2.1, Nat.le_of_eq h.2.2⟩

theorem isLmin_unique {m u v : Nat} (hu : IsLmin m u) (hv : IsLmin m v) : u = v := by
  obtain ⟨s, hs⟩ := hu.1
  obtain ⟨t, ht⟩ := hv.1
  exact Nat.le_antisymm
    (Nat.le_trans (hu.2 t ht.1 ht.2.1) (Nat.le_of_eq ht.2.2))
    (Nat.le_trans (hv.2 s hs.1 hs.2.1) (Nat.le_of_eq hs.2.2))

theorem exclude_larger {m L U : Nat} (h : LminLE m L) (lt : L < U) :
    ¬ IsLmin m U := by
  obtain ⟨s, v, mm, le⟩ := h
  exact fun hU => Nat.not_le_of_lt lt (Nat.le_trans (hU.2 s v mm) le)

/-- One literal realization is sufficient. There is no assumption concerning
the truth of any of the other three equalities. -/
theorem refutation {s : System} (h : Realizes s 11 1663200) :
    LminLE 11 1663200 ∧ 1663200 < 3326400 ∧ ¬ IsLmin 11 3326400 ∧ ¬ Conjecture1 := by
  have bound := upper_of_realizes h
  have lt : 1663200 < 3326400 := by decide
  have fourth := exclude_larger bound lt
  exact ⟨bound, lt, fourth, fun claimed => fourth claimed.2.2.2⟩

/-- Direct interpretation using arithmetic progressions and the universal
property of the LCM. No list restrictions are hidden in the conclusion. -/
theorem explicit_realization {s : System} {m L : Nat} (h : Realizes s m L) :
    (∀ c ∈ s, 0 < c.1) ∧ (s.map Prod.fst).Nodup ∧
    (∀ c ∈ s, 2 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < (c.1 : Int)) ∧
    (m ∈ s.map Prod.fst ∧ ∀ c ∈ s, m ≤ c.1) ∧
    (∀ x : Int, ∃ c ∈ s, ∃ k : Int, x = c.2 + (c.1 : Int) * k) ∧
    (∀ n : Nat, L ∣ n ↔ ∀ c ∈ s, c.1 ∣ n) := by
  refine ⟨h.1.1.1, h.1.1.2.1, h.1.2, h.2.1, ?_, ?_⟩
  · intro x
    obtain ⟨c, hc, congr⟩ := h.1.1.2.2 x
    exact ⟨c, hc, congruent_iff_progression.mp congr⟩
  · intro n
    rw [← h.2.2]
    exact moduliLCM_dvd_iff s n

/-- The value of the extended minimum as its upper cut in the naturals. -/
def Lmin (m : Nat) : Nat → Prop := LminLE m

/-- A finite value n is represented by the principal upper cut starting at n. -/
def finiteValue (n : Nat) : Nat → Prop := fun U => n ≤ U

theorem finite_of_cut_eq {m L : Nat} (h : Lmin m = finiteValue L) : IsLmin m L := by
  have lower : ∀ t, Valid t → Minimum t m → L ≤ moduliLCM t := by
    intro t vt mt
    have mem : Lmin m (moduliLCM t) := ⟨t, vt, mt, Nat.le_refl _⟩
    rw [h] at mem
    exact mem
  have attainable : Lmin m L := by
    rw [h]
    exact Nat.le_refl L
  obtain ⟨t, vt, mt, bound⟩ := attainable
  exact ⟨⟨t, vt, mt, Nat.le_antisymm bound (lower t vt mt)⟩, lower⟩

/-- Equality of cuts is precisely attainment with a universal lower bound.
The reverse implication uses the standard extensionality lemmas. -/
theorem cut_eq_iff (m L : Nat) : Lmin m = finiteValue L ↔ IsLmin m L := by
  refine ⟨finite_of_cut_eq, ?_⟩
  intro h
  funext U
  apply propext
  constructor
  · rintro ⟨s, vs, ms, le⟩
    exact Nat.le_trans (h.2 s vs ms) le
  · intro le
    obtain ⟨s, hs⟩ := h.1
    exact ⟨s, hs.1, hs.2.1, Nat.le_trans (Nat.le_of_eq hs.2.2) le⟩

/-- The empty cut is the convention L_min(m) = infinity. -/
theorem empty_iff (m : Nat) :
    (∀ U, ¬ Lmin m U) ↔ ¬ (∃ s, Valid s ∧ Minimum s m) := by
  constructor
  · rintro empty ⟨s, vs, ms⟩
    exact empty (moduliLCM s) ⟨s, vs, ms, Nat.le_refl _⟩
  · rintro noCover _ ⟨s, vs, ms, _⟩
    exact noCover ⟨s, vs, ms⟩

theorem not_four_equalities {s : System} (h : Realizes s 11 1663200) :
    ¬ (Lmin 8 = finiteValue 20160 ∧ Lmin 9 = finiteValue 75600 ∧
       Lmin 10 = finiteValue 302400 ∧ Lmin 11 = finiteValue 3326400) :=
  fun claimed => (refutation h).2.2.1 (finite_of_cut_eq claimed.2.2.2)

end Zhang

/- Zhang/Arithmetic.lean -/
namespace Zhang
open Covering

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem lengthA : witnessA.length = 278 := by rfl
theorem lengthB : witnessB.length = 278 := by rfl
theorem moduli_agree : witnessA.map Prod.fst = witnessB.map Prod.fst := by rfl
theorem distinctA : (witnessA.map Prod.fst).Nodup := by decide +kernel
theorem distinctB : (witnessB.map Prod.fst).Nodup := moduli_agree ▸ distinctA

theorem boundsA : ∀ c ∈ witnessA, 2 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < (c.1 : Int) := by
  decide +kernel

theorem boundsB : ∀ c ∈ witnessB, 2 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < (c.1 : Int) := by
  decide +kernel

theorem minimumA : Minimum witnessA 11 := by
  constructor
  · exact List.getElem_mem (l := witnessA.map Prod.fst) (n := 0) (by decide)
  · decide +kernel

theorem minimumB : Minimum witnessB 11 := by
  constructor
  · exact List.getElem_mem (l := witnessB.map Prod.fst) (n := 0) (by decide)
  · decide +kernel

theorem lcmA : moduliLCM witnessA = 1663200 := by rfl
theorem lcmB : moduliLCM witnessB = 1663200 := by rfl

theorem witnesses_differ : witnessA ≠ witnessB := by
  intro eq
  have bad : witnessA[277]? = witnessB[277]? := congrArg (fun s : System => s[277]?) eq
  change some ((1663200, 971314) : Row) = some ((1663200, 394572) : Row) at bad
  exact (by decide : (971314 : Int) ≠ 394572) (congrArg Prod.snd (Option.some.inj bad))

end Zhang

/- Zhang/TreeA.lean -/
/-! Split certificate A. Nodes give the parent modulus, residue, arity and ordered children. -/
namespace Zhang
open Covering

def A9 : Tree := .split 7560 3720 11 [.leaf 2376 1344, .leaf 220 60, .leaf 1386 822, .leaf 11880 2640, .leaf 693 3, .leaf 22 6, .leaf 110 20, .leaf 77 45, .leaf 154 136, .leaf 440 40, .leaf 11 10]
def A10 : Tree := .split 7560 6960 11 [.leaf 4158 2802, .leaf 11880 2640, .leaf 10395 1290, .leaf 22 6, .leaf 110 20, .leaf 2079 1101, .leaf 8316 2424, .leaf 440 40, .leaf 11 10, .leaf 2376 1344, .leaf 220 60]
def A8 : Tree := .split 1080 480 7 [.leaf 42 18, .leaf 210 90, .leaf 7560 2640, A9, .leaf 14 12, .leaf 756 588, A10]
def A7 : Tree := .split 360 120 3 [.leaf 1080 120, A8, .leaf 540 300]
def A6 : Tree := .split 120 0 3 [.leaf 180 0, A7, .leaf 360 240]
def A11 : Tree := .split 120 24 2 [.leaf 240 24, .leaf 80 64]
def A14 : Tree := .split 1200 72 7 [.leaf 2800 72, .leaf 14 12, .leaf 1400 1072, .leaf 42 18, .leaf 8400 4872, .leaf 4200 1872, .leaf 175 97]
def A13 : Tree := .split 600 72 2 [A14, .leaf 400 272]
def A12 : Tree := .split 120 72 5 [A13, .leaf 25 17, .leaf 100 12, .leaf 200 32, .leaf 50 2]
def A5 : Tree := .split 24 0 5 [A6, A11, .leaf 40 8, A12, .leaf 20 16]
def A18 : Tree := .split 1200 732 2 [.leaf 2400 732, .leaf 800 332]
def A22 : Tree := .split 277200 268572 2 [.leaf 352 348, .leaf 3168 876]
def A21 : Tree := .split 25200 16572 11 [.leaf 22 6, .leaf 275 247, .leaf 154 136, .leaf 693 3, .leaf 2772 948, .leaf 77 45, .leaf 792 660, .leaf 11 10, .leaf 550 372, .leaf 1386 822, A22]
def A24 : Tree := .split 50400 48972 3 [.leaf 756 588, .leaf 6048 2604, .leaf 75600 74172]
def A23 : Tree := .split 25200 23772 2 [.leaf 2016 1596, A24]
def A20 : Tree := .split 3600 2172 7 [.leaf 25200 2172, .leaf 42 18, .leaf 175 97, .leaf 504 372, A21, .leaf 14 12, A23]
def A26 : Tree := .split 7200 6972 3 [.leaf 5400 1572, .leaf 10800 3372, .leaf 864 636]
def A25 : Tree := .split 3600 3372 2 [.leaf 288 204, A26]
def A19 : Tree := .split 1200 972 3 [.leaf 3600 972, A20, A25]
def A17 : Tree := .split 240 12 5 [.leaf 100 12, .leaf 50 2, .leaf 25 17, A18, A19]
def A28 : Tree := .split 720 60 2 [.leaf 1440 60, .leaf 288 204]
def A31 : Tree := .split 55440 2460 2 [.leaf 352 348, .leaf 3168 876]
def A30 : Tree := .split 5040 2460 11 [A31, .leaf 110 20, .leaf 792 660, .leaf 2772 948, .leaf 154 136, .leaf 22 6, .leaf 1386 822, .leaf 11 10, .leaf 77 45, .leaf 693 3, .leaf 220 60]
def A34 : Tree := .split 166320 18300 2 [.leaf 352 348, .leaf 3168 876]
def A33 : Tree := .split 15120 3180 11 [.leaf 2079 1101, A34, .leaf 166320 33420, .leaf 4158 2802, .leaf 10395 1290, .leaf 110 20, .leaf 8316 2424, .leaf 11 10, .leaf 220 60, .leaf 792 660, .leaf 22 6]
def A32 : Tree := .split 5040 3180 3 [A33, .leaf 15120 8220, .leaf 540 300]
def A36 : Tree := .split 10080 4620 3 [.leaf 540 300, .leaf 6048 2604, .leaf 756 588]
def A35 : Tree := .split 5040 4620 2 [A36, .leaf 2016 1596]
def A29 : Tree := .split 720 300 7 [.leaf 210 90, .leaf 14 12, .leaf 42 18, A30, A32, .leaf 504 372, A35]
def A27 : Tree := .split 240 60 3 [A28, A29, .leaf 180 0]
def A41 : Tree := .split 50400 33468 3 [.leaf 864 636, .leaf 21600 19068, .leaf 151200 134268]
def A40 : Tree := .split 10080 3228 5 [.leaf 5600 3228, .leaf 50400 13308, .leaf 7200 1788, A41, .leaf 12600 5748]
def A39 : Tree := .split 3360 3228 3 [A40, .leaf 10080 6588, .leaf 504 372]
def A38 : Tree := .split 480 348 7 [.leaf 14 12, .leaf 280 268, .leaf 70 48, .leaf 560 108, .leaf 1120 28, .leaf 42 18, A39]
def A37 : Tree := .split 240 108 2 [.leaf 160 108, A38]
def A44 : Tree := .split 1440 924 3 [.leaf 4320 924, .leaf 864 636, .leaf 2160 1644]
def A43 : Tree := .split 720 204 2 [.leaf 288 204, A44]
def A47 : Tree := .split 55440 35724 2 [.leaf 3168 876, .leaf 352 348]
def A46 : Tree := .split 5040 444 11 [.leaf 154 136, .leaf 22 6, .leaf 1386 822, .leaf 11 10, .leaf 77 45, .leaf 693 3, .leaf 3465 2964, A47, .leaf 55 9, .leaf 792 660, .leaf 2772 948]
def A49 : Tree := .split 10080 2604 3 [.leaf 6048 2604, .leaf 756 588, .leaf 30240 22764]
def A48 : Tree := .split 5040 2604 2 [A49, .leaf 2016 1596]
def A45 : Tree := .split 720 444 7 [A46, .leaf 2520 1164, .leaf 504 372, A48, .leaf 35 34, .leaf 14 12, .leaf 42 18]
def A42 : Tree := .split 240 204 3 [A43, A45, .leaf 720 684]
def A16 : Tree := .split 48 12 5 [A17, A27, A37, .leaf 20 16, A42]
def A15 : Tree := .split 24 12 2 [A16, .leaf 48 36]
def A4 : Tree := .split 12 0 2 [A5, A15]
def A52 : Tree := .split 420 342 5 [.leaf 25 17, .leaf 350 62, .leaf 700 482, .leaf 50 2, .leaf 175 97]
def A51 : Tree := .split 84 6 5 [.leaf 140 6, .leaf 210 90, .leaf 35 34, .leaf 70 48, A52]
def A56 : Tree := .split 1008 66 11 [.leaf 3696 66, .leaf 88 18, .leaf 693 3, .leaf 11 10, .leaf 22 6, .leaf 44 2, .leaf 11088 6114, .leaf 5544 1578, .leaf 77 45, .leaf 1386 822, .leaf 154 136]
def A59 : Tree := .split 33264 13506 2 [.leaf 9504 4002, .leaf 66528 46770]
def A58 : Tree := .split 3024 1410 11 [.leaf 44 2, .leaf 77 45, .leaf 3696 66, .leaf 11 10, A59, .leaf 33264 16530, .leaf 88 18, .leaf 22 6, .leaf 4752 1842, .leaf 154 136, .leaf 16632 15018]
def A57 : Tree := .split 1008 402 3 [.leaf 3024 402, A58, .leaf 1512 906]
def A55 : Tree := .split 336 66 3 [A56, A57, .leaf 1008 738]
def A54 : Tree := .split 168 66 2 [A55, .leaf 336 234]
def A53 : Tree := .split 84 66 2 [A54, .leaf 168 150]
def A62 : Tree := .split 336 162 2 [.leaf 224 162, .leaf 672 498]
def A61 : Tree := .split 168 162 2 [A62, .leaf 112 106]
def A60 : Tree := .split 84 78 2 [.leaf 56 22, A61]
def A50 : Tree := .split 12 6 7 [A51, .leaf 42 18, .leaf 28 2, .leaf 84 42, .leaf 14 12, A53, A60]
def A3 : Tree := .split 6 0 2 [A4, A50]
def A69 : Tree := .split 5280 332 5 [.leaf 800 332, .leaf 100 12, .leaf 25 17, .leaf 3300 2972, .leaf 50 2]
def A68 : Tree := .split 1056 332 5 [A69, .leaf 160 108, .leaf 1760 684, .leaf 660 200, .leaf 20 16]
def A67 : Tree := .split 528 332 2 [A68, .leaf 1056 860]
def A66 : Tree := .split 264 68 2 [.leaf 528 68, A67]
def A72 : Tree := .split 2640 1784 3 [.leaf 3960 1784, .leaf 7920 4424, .leaf 1584 728]
def A71 : Tree := .split 1320 464 2 [.leaf 80 64, A72]
def A73 : Tree := .split 1320 992 5 [.leaf 25 17, .leaf 100 12, .leaf 200 32, .leaf 50 2, .leaf 3300 2972]
def A70 : Tree := .split 264 200 5 [.leaf 660 200, A71, .leaf 40 8, A73, .leaf 20 16]
def A65 : Tree := .split 132 68 2 [A66, A70]
def A64 : Tree := .split 66 2 2 [.leaf 44 2, A65]
def A77 : Tree := .split 1980 746 3 [.leaf 5940 746, .leaf 27 26, .leaf 1188 1142]
def A76 : Tree := .split 660 86 3 [.leaf 396 86, A77, .leaf 990 416]
def A75 : Tree := .split 330 86 2 [A76, .leaf 20 16]
def A81 : Tree := .split 9900 9062 3 [.leaf 29700 9062, .leaf 1188 1142, .leaf 27 26]
def A80 : Tree := .split 3300 2462 3 [.leaf 396 86, .leaf 4950 812, A81]
def A79 : Tree := .split 1650 812 2 [.leaf 100 12, A80]
def A78 : Tree := .split 330 152 5 [.leaf 50 2, .leaf 825 482, A79, .leaf 25 17, .leaf 550 372]
def A83 : Tree := .split 990 548 3 [.leaf 2970 548, .leaf 27 26, .leaf 1485 1043]
def A84 : Tree := .split 990 878 2 [.leaf 396 86, .leaf 1980 1868]
def A82 : Tree := .split 330 218 3 [.leaf 495 218, A83, A84]
def A74 : Tree := .split 66 20 5 [.leaf 110 20, A75, A78, A82, .leaf 55 9]
def A89 : Tree := .split 3696 2402 2 [.leaf 224 162, .leaf 2464 1170]
def A88 : Tree := .split 1848 554 2 [.leaf 112 106, A89]
def A87 : Tree := .split 924 554 2 [A88, .leaf 56 22]
def A91 : Tree := .split 4620 1742 5 [.leaf 25 17, .leaf 350 62, .leaf 700 482, .leaf 50 2, .leaf 175 97]
def A90 : Tree := .split 924 818 5 [.leaf 70 48, A91, .leaf 140 6, .leaf 165 125, .leaf 35 34]
def A86 : Tree := .split 132 26 7 [.leaf 14 12, .leaf 231 158, .leaf 154 136, .leaf 28 2, A87, .leaf 924 686, A90]
def A96 : Tree := .split 19800 9332 3 [.leaf 59400 9332, .leaf 27 26, .leaf 7425 4382]
def A95 : Tree := .split 6600 2732 3 [.leaf 19800 2732, A96, .leaf 9900 6032]
def A94 : Tree := .split 3300 2732 2 [A95, .leaf 200 32]
def A93 : Tree := .split 660 92 5 [.leaf 25 17, .leaf 50 2, .leaf 100 12, .leaf 1650 422, A94]
def A99 : Tree := .split 9240 2864 2 [.leaf 80 64, .leaf 1680 344]
def A98 : Tree := .split 4620 2864 2 [A99, .leaf 616 92]
def A97 : Tree := .split 660 224 7 [.leaf 385 224, .leaf 770 114, .leaf 231 158, .leaf 35 34, A98, .leaf 154 136, .leaf 14 12]
def A101 : Tree := .split 1320 1148 7 [.leaf 4620 1148, .leaf 231 158, .leaf 616 92, .leaf 14 12, .leaf 280 268, .leaf 70 48, .leaf 154 136]
def A100 : Tree := .split 660 488 2 [.leaf 40 8, A101]
def A92 : Tree := .split 132 92 5 [A93, A97, .leaf 20 16, A100, .leaf 165 125]
def A85 : Tree := .split 66 26 2 [A86, A92]
def A105 : Tree := .split 1320 104 2 [.leaf 2640 104, .leaf 80 64]
def A104 : Tree := .split 660 104 2 [A105, .leaf 1320 764]
def A110 : Tree := .split 15840 10268 3 [.leaf 47520 10268, .leaf 27 26, .leaf 23760 18188]
def A111 : Tree := .split 15840 15548 7 [.leaf 110880 15548, .leaf 1120 28, .leaf 70 48, .leaf 14 12, .leaf 27720 23468, .leaf 560 108, .leaf 280 268]
def A109 : Tree := .split 5280 4988 3 [.leaf 15840 4988, A110, A111]
def A108 : Tree := .split 2640 2348 2 [.leaf 160 108, A109]
def A107 : Tree := .split 1320 1028 2 [.leaf 880 148, A108]
def A106 : Tree := .split 660 368 2 [.leaf 40 8, A107]
def A113 : Tree := .split 3300 632 2 [.leaf 200 32, .leaf 2200 1732]
def A112 : Tree := .split 660 632 5 [A113, .leaf 25 17, .leaf 50 2, .leaf 100 12, .leaf 275 247]
def A103 : Tree := .split 132 104 5 [A104, .leaf 20 16, A106, .leaf 220 60, A112]
def A102 : Tree := .split 66 38 2 [.leaf 132 38, A103]
def A115 : Tree := .split 198 44 3 [.leaf 594 44, .leaf 27 26, .leaf 297 143]
def A114 : Tree := .split 66 44 3 [A115, .leaf 99 11, .leaf 198 176]
def A121 : Tree := .split 18480 2828 2 [.leaf 160 108, .leaf 1120 28]
def A120 : Tree := .split 9240 2828 2 [A121, .leaf 6160 5908]
def A119 : Tree := .split 1320 188 7 [.leaf 70 48, .leaf 77 45, A120, .leaf 462 452, .leaf 1848 1772, .leaf 14 12, .leaf 280 268]
def A118 : Tree := .split 660 188 2 [A119, .leaf 40 8]
def A124 : Tree := .split 23100 1772 2 [.leaf 1848 1772, .leaf 1400 1072]
def A126 : Tree := .split 46200 18272 2 [.leaf 400 272, .leaf 2800 72]
def A125 : Tree := .split 23100 18272 2 [A126, .leaf 15400 10572]
def A123 : Tree := .split 3300 1772 7 [A124, .leaf 462 452, .leaf 7700 672, .leaf 77 45, .leaf 175 97, A125, .leaf 14 12]
def A127 : Tree := .split 3300 2432 2 [.leaf 200 32, .leaf 6600 5732]
def A122 : Tree := .split 660 452 5 [.leaf 50 2, .leaf 100 12, A123, A127, .leaf 25 17]
def A130 : Tree := .split 13860 6524 3 [.leaf 20790 6524, .leaf 27 26, .leaf 41580 34244]
def A129 : Tree := .split 4620 1904 3 [.leaf 13860 1904, A130, .leaf 6930 4214]
def A132 : Tree := .split 9240 4544 2 [.leaf 80 64, .leaf 1680 344]
def A131 : Tree := .split 4620 4544 2 [A132, .leaf 1848 1772]
def A128 : Tree := .split 660 584 7 [.leaf 77 45, .leaf 14 12, A129, .leaf 1155 254, .leaf 462 452, .leaf 35 34, A131]
def A117 : Tree := .split 132 56 5 [.leaf 20 16, A118, .leaf 330 320, A122, A128]
def A135 : Tree := .split 1848 386 2 [.leaf 1232 386, .leaf 112 106]
def A134 : Tree := .split 924 386 2 [A135, .leaf 56 22]
def A137 : Tree := .split 4620 3422 5 [.leaf 175 97, .leaf 25 17, .leaf 350 62, .leaf 700 482, .leaf 50 2]
def A136 : Tree := .split 924 650 5 [.leaf 330 320, .leaf 35 34, .leaf 70 48, A137, .leaf 140 6]
def A133 : Tree := .split 132 122 7 [.leaf 77 45, .leaf 28 2, A134, .leaf 308 210, A136, .leaf 14 12, .leaf 462 452]
def A116 : Tree := .split 66 56 2 [A117, A133]
def A139 : Tree := .split 132 62 2 [.leaf 264 62, .leaf 88 18]
def A143 : Tree := .split 6600 5672 2 [.leaf 13200 5672, .leaf 400 272]
def A142 : Tree := .split 1320 392 5 [.leaf 25 17, .leaf 100 12, .leaf 200 32, .leaf 50 2, A143]
def A146 : Tree := .split 18480 7784 5 [.leaf 92400 7784, .leaf 11550 3164, .leaf 4400 744, .leaf 1100 524, .leaf 5775 854]
def A147 : Tree := .split 18480 15704 5 [.leaf 23100 15704, .leaf 30800 3384, .leaf 3850 2614, .leaf 4400 744, .leaf 1100 524]
def A145 : Tree := .split 2640 2504 7 [.leaf 14 12, .leaf 35 34, A146, .leaf 1680 344, .leaf 1540 744, A147, .leaf 2310 2174]
def A144 : Tree := .split 1320 1184 2 [.leaf 80 64, A145]
def A141 : Tree := .split 264 128 5 [.leaf 40 8, A142, .leaf 20 16, .leaf 440 40, A144]
def A152 : Tree := .split 26400 5804 7 [.leaf 61600 5804, .leaf 2310 2174, .leaf 5775 854, .leaf 23100 15704, .leaf 35 34, .leaf 1540 744, .leaf 14 12]
def A154 : Tree := .split 79200 37484 3 [.leaf 237600 37484, .leaf 14850 12734, .leaf 27 26]
def A153 : Tree := .split 26400 11084 3 [.leaf 79200 11084, A154, .leaf 2475 2009]
def A155 : Tree := .split 26400 16364 7 [.leaf 14 12, .leaf 184800 42764, .leaf 2310 2174, .leaf 11550 3164, .leaf 3850 2614, .leaf 35 34, .leaf 1540 744]
def A151 : Tree := .split 5280 524 5 [.leaf 1100 524, A152, A153, A155, .leaf 8800 4044]
def A156 : Tree := .split 5280 3692 5 [.leaf 25 17, .leaf 26400 8972, .leaf 50 2, .leaf 800 332, .leaf 100 12]
def A150 : Tree := .split 1056 524 5 [A151, .leaf 5280 1580, .leaf 20 16, A156, .leaf 160 108]
def A149 : Tree := .split 528 524 2 [A150, .leaf 352 348]
def A148 : Tree := .split 264 260 2 [.leaf 176 84, A149]
def A140 : Tree := .split 132 128 2 [A141, A148]
def A138 : Tree := .split 66 62 2 [A139, A140]
def A63 : Tree := .split 6 2 11 [A64, .leaf 66 8, .leaf 33 14, A74, A85, .leaf 11 10, A102, A114, .leaf 22 6, A116, A138]
def A162 : Tree := .split 6300 184 3 [.leaf 2700 184, .leaf 1350 1084, .leaf 18900 12784]
def A165 : Tree := .split 138600 90904 2 [.leaf 277200 90904, .leaf 80 64]
def A164 : Tree := .split 69300 21604 2 [.leaf 138600 21604, A165]
def A167 : Tree := .split 138600 65704 2 [.leaf 39600 26104, .leaf 80 64]
def A166 : Tree := .split 69300 65704 2 [A167, .leaf 46200 42604]
def A163 : Tree := .split 6300 2704 11 [.leaf 55 9, .leaf 22 6, .leaf 69300 15304, A164, .leaf 1925 954, .leaf 17325 16879, .leaf 34650 5854, .leaf 11 10, .leaf 1540 744, .leaf 770 114, A166]
def A161 : Tree := .split 1260 184 5 [A162, .leaf 6300 1444, A163, .leaf 900 364, .leaf 2100 1024]
def A160 : Tree := .split 180 4 7 [.leaf 21 4, A161, .leaf 126 112, .leaf 14 12, .leaf 630 94, .leaf 1260 904, .leaf 35 34]
def A169 : Tree := .split 1260 484 3 [.leaf 189 106, .leaf 3780 1744, .leaf 135 34]
def A170 : Tree := .split 1260 1024 3 [.leaf 945 79, .leaf 1890 394, .leaf 135 34]
def A168 : Tree := .split 180 124 7 [.leaf 14 12, .leaf 315 304, A169, .leaf 35 34, .leaf 21 4, A170, .leaf 63 7]
def A159 : Tree := .split 60 4 3 [A160, .leaf 45 19, A168]
def A174 : Tree := .split 1680 28 2 [.leaf 1120 28, .leaf 160 108]
def A175 : Tree := .split 1680 868 3 [.leaf 126 112, .leaf 5040 2548, .leaf 63 7]
def A173 : Tree := .split 840 28 2 [A174, A175]
def A172 : Tree := .split 120 28 7 [A173, .leaf 840 148, .leaf 280 268, .leaf 105 73, .leaf 21 4, .leaf 14 12, .leaf 70 48]
def A171 : Tree := .split 60 28 2 [A172, .leaf 40 8]
def A180 : Tree := .split 3600 472 7 [.leaf 1050 472, .leaf 14 12, .leaf 126 112, .leaf 2800 72, .leaf 21 4, .leaf 175 97, .leaf 1400 1072]
def A179 : Tree := .split 1800 472 2 [A180, .leaf 400 272]
def A178 : Tree := .split 900 472 2 [A179, .leaf 1800 1372]
def A182 : Tree := .split 6300 5272 3 [.leaf 675 547, .leaf 4725 2122, .leaf 189 106]
def A181 : Tree := .split 900 772 7 [.leaf 1575 772, .leaf 175 97, .leaf 1050 472, .leaf 63 7, .leaf 21 4, A182, .leaf 14 12]
def A177 : Tree := .split 300 172 3 [.leaf 225 172, A178, A181]
def A176 : Tree := .split 60 52 5 [.leaf 50 2, .leaf 100 12, A177, .leaf 75 7, .leaf 25 17]
def A158 : Tree := .split 12 4 5 [A159, .leaf 20 16, A171, .leaf 15 10, A176]
def A185 : Tree := .split 420 94 3 [.leaf 630 94, .leaf 45 19, .leaf 315 304]
def A186 : Tree := .split 420 262 5 [.leaf 525 262, .leaf 75 7, .leaf 50 2, .leaf 1050 472, .leaf 25 17]
def A184 : Tree := .split 84 10 5 [.leaf 15 10, A185, .leaf 105 73, A186, .leaf 420 346]
def A193 : Tree := .split 110880 13714 3 [.leaf 189 106, .leaf 332640 124594, .leaf 135 34]
def A192 : Tree := .split 36960 13714 3 [A193, .leaf 22176 6322, .leaf 45 19]
def A195 : Tree := .split 110880 33874 3 [.leaf 83160 33874, .leaf 135 34, .leaf 189 106]
def A194 : Tree := .split 36960 33874 3 [A195, .leaf 55440 15394, .leaf 45 19]
def A191 : Tree := .split 3360 274 11 [.leaf 11 10, .leaf 2464 1170, .leaf 55 9, .leaf 3080 1114, A192, .leaf 44 2, .leaf 88 18, .leaf 1232 386, .leaf 22 6, .leaf 7392 946, A194]
def A196 : Tree := .split 3360 946 11 [.leaf 7392 946, .leaf 18480 4306, .leaf 11 10, .leaf 2464 1170, .leaf 36960 14386, .leaf 9240 8506, .leaf 12320 8786, .leaf 44 2, .leaf 88 18, .leaf 1232 386, .leaf 22 6]
def A199 : Tree := .split 50400 6322 11 [.leaf 22176 6322, .leaf 22 6, .leaf 2464 1170, .leaf 44 2, .leaf 7392 946, .leaf 550 372, .leaf 88 18, .leaf 275 247, .leaf 554400 409522, .leaf 1232 386, .leaf 11 10]
def A200 : Tree := .split 50400 39922 3 [.leaf 4725 2122, .leaf 675 547, .leaf 189 106]
def A198 : Tree := .split 16800 6322 3 [A199, .leaf 225 172, A200]
def A197 : Tree := .split 3360 2962 5 [.leaf 16800 2962, A198, .leaf 75 7, .leaf 25 17, .leaf 50 2]
def A190 : Tree := .split 672 274 5 [A191, A196, .leaf 3360 1618, .leaf 15 10, A197]
def A189 : Tree := .split 336 274 2 [A190, .leaf 224 162]
def A188 : Tree := .split 168 106 2 [.leaf 112 106, A189]
def A187 : Tree := .split 84 22 2 [.leaf 56 22, A188]
def A202 : Tree := .split 420 202 5 [.leaf 50 2, .leaf 175 97, .leaf 25 17, .leaf 350 62, .leaf 75 7]
def A201 : Tree := .split 84 34 5 [.leaf 35 34, .leaf 70 48, A202, .leaf 140 6, .leaf 15 10]
def A203 : Tree := .split 84 70 3 [.leaf 63 7, .leaf 252 154, .leaf 126 112]
def A183 : Tree := .split 12 10 7 [A184, A187, A201, .leaf 21 4, .leaf 28 2, A203, .leaf 14 12]
def A157 : Tree := .split 6 4 2 [A158, A183]
def A2 : Tree := .split 2 0 3 [A3, A63, A157]
def A209 : Tree := .split 600 487 2 [.leaf 16 7, .leaf 1200 1087]
def A208 : Tree := .split 300 187 2 [.leaf 600 187, A209]
def A207 : Tree := .split 150 37 2 [.leaf 300 37, A208]
def A212 : Tree := .split 3150 547 3 [.leaf 675 547, .leaf 189 106, .leaf 4725 2122]
def A213 : Tree := .split 3150 1447 3 [.leaf 9450 1447, .leaf 675 547, .leaf 378 187]
def A211 : Tree := .split 450 97 7 [.leaf 175 97, A212, .leaf 3150 997, A213, .leaf 63 7, .leaf 1575 772, .leaf 21 4]
def A210 : Tree := .split 150 97 3 [A211, .leaf 450 247, .leaf 225 172]
def A206 : Tree := .split 30 7 5 [.leaf 75 7, A207, .leaf 25 17, A210, .leaf 150 127]
def A217 : Tree := .split 240 223 2 [.leaf 32 31, .leaf 480 463]
def A216 : Tree := .split 120 103 2 [.leaf 16 7, A217]
def A215 : Tree := .split 60 43 2 [.leaf 120 43, A216]
def A214 : Tree := .split 30 13 2 [.leaf 60 13, A215]
def A220 : Tree := .split 270 79 7 [.leaf 945 79, .leaf 35 34, .leaf 315 304, .leaf 63 7, .leaf 21 4, .leaf 189 106, .leaf 378 187]
def A219 : Tree := .split 90 79 3 [A220, .leaf 135 34, .leaf 270 259]
def A218 : Tree := .split 30 19 3 [.leaf 45 19, .leaf 90 49, A219]
def A205 : Tree := .split 6 1 5 [.leaf 30 1, A206, A214, A218, .leaf 15 10]
def A224 : Tree := .split 48 15 2 [.leaf 96 15, .leaf 32 31]
def A223 : Tree := .split 24 15 2 [A224, .leaf 16 7]
def A222 : Tree := .split 12 3 2 [.leaf 24 3, A223]
def A221 : Tree := .split 6 3 2 [A222, .leaf 12 9]
def A228 : Tree := .split 72 23 2 [.leaf 16 7, .leaf 144 95]
def A227 : Tree := .split 36 23 2 [A228, .leaf 72 59]
def A226 : Tree := .split 18 5 2 [.leaf 36 5, A227]
def A232 : Tree := .split 216 143 2 [.leaf 432 143, .leaf 16 7]
def A231 : Tree := .split 108 35 2 [.leaf 216 35, A232]
def A230 : Tree := .split 54 35 2 [A231, .leaf 108 89]
def A229 : Tree := .split 18 17 3 [.leaf 54 17, A230, .leaf 27 26]
def A225 : Tree := .split 6 5 3 [A226, .leaf 18 11, A229]
def A204 : Tree := .split 2 1 3 [A205, A221, A225]
def A1 : Tree := .split 1 0 2 [A2, A204]

end Zhang

/- Zhang/TreeB.lean -/
/-! Split certificate B. Nodes give the parent modulus, residue, arity and ordered children. -/
namespace Zhang
open Covering

def B9 : Tree := .split 7560 3720 11 [.leaf 2376 1344, .leaf 220 60, .leaf 1386 822, .leaf 11880 2640, .leaf 693 3, .leaf 22 6, .leaf 110 20, .leaf 77 45, .leaf 154 136, .leaf 440 40, .leaf 11 10]
def B11 : Tree := .split 83160 6960 5 [.leaf 37800 6960, .leaf 103950 90120, .leaf 51975 17355, .leaf 207900 48540, .leaf 415800 339600]
def B10 : Tree := .split 7560 6960 11 [B11, .leaf 11880 2640, .leaf 10395 1290, .leaf 22 6, .leaf 110 20, .leaf 2079 1101, .leaf 8316 2424, .leaf 440 40, .leaf 11 10, .leaf 2376 1344, .leaf 220 60]
def B8 : Tree := .split 1080 480 7 [.leaf 42 18, .leaf 210 90, .leaf 7560 2640, B9, .leaf 14 12, .leaf 756 588, B10]
def B7 : Tree := .split 360 120 3 [.leaf 1080 120, B8, .leaf 540 300]
def B6 : Tree := .split 120 0 3 [.leaf 180 0, B7, .leaf 360 240]
def B12 : Tree := .split 120 24 2 [.leaf 240 24, .leaf 80 64]
def B15 : Tree := .split 1200 72 7 [.leaf 2800 72, .leaf 14 12, .leaf 1400 1072, .leaf 42 18, .leaf 8400 4872, .leaf 4200 1872, .leaf 175 97]
def B14 : Tree := .split 600 72 2 [B15, .leaf 400 272]
def B13 : Tree := .split 120 72 5 [B14, .leaf 25 17, .leaf 100 12, .leaf 200 32, .leaf 50 2]
def B5 : Tree := .split 24 0 5 [B6, B12, .leaf 40 8, B13, .leaf 20 16]
def B19 : Tree := .split 1200 732 2 [.leaf 2400 732, .leaf 800 332]
def B24 : Tree := .split 554400 394572 3 [.leaf 1663200 394572, .leaf 21600 20172, .leaf 66528 39756]
def B23 : Tree := .split 277200 117372 2 [.leaf 22176 6492, B24]
def B22 : Tree := .split 25200 16572 11 [.leaf 22 6, .leaf 275 247, .leaf 154 136, .leaf 693 3, B23, .leaf 77 45, .leaf 792 660, .leaf 11 10, .leaf 550 372, .leaf 1386 822, .leaf 2772 2460]
def B26 : Tree := .split 50400 48972 3 [.leaf 756 588, .leaf 6048 2604, .leaf 21600 20172]
def B25 : Tree := .split 25200 23772 2 [.leaf 2016 1596, B26]
def B21 : Tree := .split 3600 2172 7 [.leaf 25200 2172, .leaf 42 18, .leaf 175 97, .leaf 504 372, B22, .leaf 14 12, B25]
def B28 : Tree := .split 7200 6972 3 [.leaf 5400 1572, .leaf 10800 3372, .leaf 864 636]
def B27 : Tree := .split 3600 3372 2 [.leaf 288 204, B28]
def B20 : Tree := .split 1200 972 3 [.leaf 3600 972, B21, B27]
def B18 : Tree := .split 240 12 5 [.leaf 100 12, .leaf 50 2, .leaf 25 17, B19, B20]
def B30 : Tree := .split 720 60 2 [.leaf 1440 60, .leaf 288 204]
def B34 : Tree := .split 110880 17580 3 [.leaf 540 300, .leaf 23760 9660, .leaf 66528 39756]
def B33 : Tree := .split 55440 17580 2 [B34, .leaf 22176 6492]
def B32 : Tree := .split 5040 2460 11 [.leaf 2772 2460, .leaf 110 20, .leaf 792 660, B33, .leaf 154 136, .leaf 22 6, .leaf 1386 822, .leaf 11 10, .leaf 77 45, .leaf 693 3, .leaf 220 60]
def B37 : Tree := .split 166320 48540 5 [.leaf 207900 48540, .leaf 277200 214860, .leaf 51975 17355, .leaf 831600 547500, .leaf 103950 90120]
def B36 : Tree := .split 15120 3180 11 [.leaf 2079 1101, .leaf 83160 18300, .leaf 23760 9660, B37, .leaf 10395 1290, .leaf 110 20, .leaf 8316 2424, .leaf 11 10, .leaf 220 60, .leaf 792 660, .leaf 22 6]
def B35 : Tree := .split 5040 3180 3 [B36, .leaf 15120 8220, .leaf 540 300]
def B39 : Tree := .split 10080 4620 3 [.leaf 540 300, .leaf 6048 2604, .leaf 756 588]
def B38 : Tree := .split 5040 4620 2 [B39, .leaf 2016 1596]
def B31 : Tree := .split 720 300 7 [.leaf 210 90, .leaf 14 12, .leaf 42 18, B32, B35, .leaf 504 372, B38]
def B29 : Tree := .split 240 60 3 [B30, B31, .leaf 180 0]
def B44 : Tree := .split 50400 13308 3 [.leaf 75600 13308, .leaf 864 636, .leaf 151200 114108]
def B43 : Tree := .split 10080 3228 5 [.leaf 5600 3228, B44, .leaf 7200 1788, .leaf 50400 33468, .leaf 12600 5748]
def B42 : Tree := .split 3360 3228 3 [B43, .leaf 10080 6588, .leaf 504 372]
def B41 : Tree := .split 480 348 7 [.leaf 14 12, .leaf 280 268, .leaf 70 48, .leaf 560 108, .leaf 1120 28, .leaf 42 18, B42]
def B40 : Tree := .split 240 108 2 [.leaf 160 108, B41]
def B47 : Tree := .split 1440 924 3 [.leaf 4320 924, .leaf 864 636, .leaf 2160 1644]
def B46 : Tree := .split 720 204 2 [.leaf 288 204, B47]
def B50 : Tree := .split 55440 50844 2 [.leaf 22176 6492, .leaf 1760 684]
def B49 : Tree := .split 5040 444 11 [.leaf 154 136, .leaf 22 6, .leaf 1386 822, .leaf 11 10, .leaf 77 45, .leaf 693 3, .leaf 3465 2964, .leaf 2772 2460, .leaf 55 9, .leaf 792 660, B50]
def B52 : Tree := .split 10080 2604 3 [.leaf 6048 2604, .leaf 756 588, .leaf 30240 22764]
def B51 : Tree := .split 5040 2604 2 [B52, .leaf 2016 1596]
def B48 : Tree := .split 720 444 7 [B49, .leaf 2520 1164, .leaf 504 372, B51, .leaf 35 34, .leaf 14 12, .leaf 42 18]
def B45 : Tree := .split 240 204 3 [B46, B48, .leaf 720 684]
def B17 : Tree := .split 48 12 5 [B18, B29, B40, .leaf 20 16, B45]
def B16 : Tree := .split 24 12 2 [B17, .leaf 48 36]
def B4 : Tree := .split 12 0 2 [B5, B16]
def B55 : Tree := .split 420 342 5 [.leaf 25 17, .leaf 350 62, .leaf 700 482, .leaf 50 2, .leaf 175 97]
def B54 : Tree := .split 84 6 5 [.leaf 140 6, .leaf 210 90, .leaf 35 34, .leaf 70 48, B55]
def B59 : Tree := .split 1008 66 11 [.leaf 3696 66, .leaf 88 18, .leaf 693 3, .leaf 11 10, .leaf 22 6, .leaf 44 2, .leaf 11088 6114, .leaf 5544 1578, .leaf 77 45, .leaf 1386 822, .leaf 154 136]
def B61 : Tree := .split 3024 1410 11 [.leaf 44 2, .leaf 77 45, .leaf 3696 66, .leaf 11 10, .leaf 4158 1032, .leaf 33264 16530, .leaf 88 18, .leaf 22 6, .leaf 4752 1842, .leaf 154 136, .leaf 16632 15018]
def B60 : Tree := .split 1008 402 3 [.leaf 3024 402, B61, .leaf 1512 906]
def B58 : Tree := .split 336 66 3 [B59, B60, .leaf 1008 738]
def B57 : Tree := .split 168 66 2 [B58, .leaf 336 234]
def B56 : Tree := .split 84 66 2 [B57, .leaf 168 150]
def B64 : Tree := .split 336 162 2 [.leaf 224 162, .leaf 672 498]
def B63 : Tree := .split 168 162 2 [B64, .leaf 112 106]
def B62 : Tree := .split 84 78 2 [.leaf 56 22, B63]
def B53 : Tree := .split 12 6 7 [B54, .leaf 42 18, .leaf 28 2, .leaf 84 42, .leaf 14 12, B56, B62]
def B3 : Tree := .split 6 0 2 [B4, B53]
def B71 : Tree := .split 5280 332 5 [.leaf 800 332, .leaf 100 12, .leaf 25 17, .leaf 3300 2972, .leaf 50 2]
def B70 : Tree := .split 1056 332 5 [B71, .leaf 160 108, .leaf 1760 684, .leaf 660 200, .leaf 20 16]
def B69 : Tree := .split 528 332 2 [B70, .leaf 1056 860]
def B68 : Tree := .split 264 68 2 [.leaf 528 68, B69]
def B74 : Tree := .split 2640 1784 3 [.leaf 3960 1784, .leaf 7920 4424, .leaf 1584 728]
def B73 : Tree := .split 1320 464 2 [.leaf 80 64, B74]
def B75 : Tree := .split 1320 992 5 [.leaf 25 17, .leaf 100 12, .leaf 200 32, .leaf 50 2, .leaf 3300 2972]
def B72 : Tree := .split 264 200 5 [.leaf 660 200, B73, .leaf 40 8, B75, .leaf 20 16]
def B67 : Tree := .split 132 68 2 [B68, B72]
def B66 : Tree := .split 66 2 2 [.leaf 44 2, B67]
def B79 : Tree := .split 1980 746 3 [.leaf 5940 746, .leaf 27 26, .leaf 1188 1142]
def B78 : Tree := .split 660 86 3 [.leaf 396 86, B79, .leaf 990 416]
def B77 : Tree := .split 330 86 2 [B78, .leaf 20 16]
def B83 : Tree := .split 9900 9062 3 [.leaf 29700 9062, .leaf 1188 1142, .leaf 27 26]
def B82 : Tree := .split 3300 2462 3 [.leaf 396 86, .leaf 4950 812, B83]
def B81 : Tree := .split 1650 812 2 [.leaf 100 12, B82]
def B80 : Tree := .split 330 152 5 [.leaf 50 2, .leaf 825 482, B81, .leaf 25 17, .leaf 550 372]
def B85 : Tree := .split 990 548 3 [.leaf 2970 548, .leaf 27 26, .leaf 1485 1043]
def B86 : Tree := .split 990 878 2 [.leaf 396 86, .leaf 1980 1868]
def B84 : Tree := .split 330 218 3 [.leaf 495 218, B85, B86]
def B76 : Tree := .split 66 20 5 [.leaf 110 20, B77, B80, B84, .leaf 55 9]
def B91 : Tree := .split 3696 2402 2 [.leaf 224 162, .leaf 2464 1170]
def B90 : Tree := .split 1848 554 2 [.leaf 112 106, B91]
def B89 : Tree := .split 924 554 2 [B90, .leaf 56 22]
def B93 : Tree := .split 4620 1742 5 [.leaf 25 17, .leaf 350 62, .leaf 700 482, .leaf 50 2, .leaf 175 97]
def B92 : Tree := .split 924 818 5 [.leaf 70 48, B93, .leaf 140 6, .leaf 165 125, .leaf 35 34]
def B88 : Tree := .split 132 26 7 [.leaf 14 12, .leaf 231 158, .leaf 154 136, .leaf 28 2, B89, .leaf 924 686, B92]
def B98 : Tree := .split 19800 9332 3 [.leaf 14850 9332, .leaf 27 26, .leaf 59400 48932]
def B97 : Tree := .split 6600 2732 3 [.leaf 19800 2732, B98, .leaf 9900 6032]
def B96 : Tree := .split 3300 2732 2 [B97, .leaf 200 32]
def B95 : Tree := .split 660 92 5 [.leaf 25 17, .leaf 50 2, .leaf 100 12, .leaf 1650 422, B96]
def B101 : Tree := .split 9240 2864 2 [.leaf 80 64, .leaf 1680 344]
def B100 : Tree := .split 4620 2864 2 [B101, .leaf 616 92]
def B99 : Tree := .split 660 224 7 [.leaf 385 224, .leaf 770 114, .leaf 231 158, .leaf 35 34, B100, .leaf 154 136, .leaf 14 12]
def B103 : Tree := .split 1320 1148 7 [.leaf 4620 1148, .leaf 231 158, .leaf 616 92, .leaf 14 12, .leaf 280 268, .leaf 70 48, .leaf 154 136]
def B102 : Tree := .split 660 488 2 [.leaf 40 8, B103]
def B94 : Tree := .split 132 92 5 [B95, B99, .leaf 20 16, B102, .leaf 165 125]
def B87 : Tree := .split 66 26 2 [B88, B94]
def B107 : Tree := .split 1320 104 2 [.leaf 2640 104, .leaf 80 64]
def B106 : Tree := .split 660 104 2 [B107, .leaf 1320 764]
def B112 : Tree := .split 15840 10268 3 [.leaf 47520 10268, .leaf 27 26, .leaf 9504 3932]
def B113 : Tree := .split 15840 15548 7 [.leaf 55440 15548, .leaf 1120 28, .leaf 70 48, .leaf 14 12, .leaf 27720 23468, .leaf 560 108, .leaf 280 268]
def B111 : Tree := .split 5280 4988 3 [.leaf 15840 4988, B112, B113]
def B110 : Tree := .split 2640 2348 2 [.leaf 160 108, B111]
def B109 : Tree := .split 1320 1028 2 [.leaf 880 148, B110]
def B108 : Tree := .split 660 368 2 [.leaf 40 8, B109]
def B115 : Tree := .split 3300 632 2 [.leaf 200 32, .leaf 2200 1732]
def B114 : Tree := .split 660 632 5 [B115, .leaf 25 17, .leaf 50 2, .leaf 100 12, .leaf 275 247]
def B105 : Tree := .split 132 104 5 [B106, .leaf 20 16, B108, .leaf 220 60, B114]
def B104 : Tree := .split 66 38 2 [.leaf 132 38, B105]
def B117 : Tree := .split 198 44 3 [.leaf 594 44, .leaf 27 26, .leaf 297 143]
def B116 : Tree := .split 66 44 3 [B117, .leaf 99 11, .leaf 198 176]
def B123 : Tree := .split 18480 2828 2 [.leaf 160 108, .leaf 1120 28]
def B122 : Tree := .split 9240 2828 2 [B123, .leaf 6160 5908]
def B121 : Tree := .split 1320 188 7 [.leaf 70 48, .leaf 77 45, B122, .leaf 462 452, .leaf 1848 1772, .leaf 14 12, .leaf 280 268]
def B120 : Tree := .split 660 188 2 [B121, .leaf 40 8]
def B126 : Tree := .split 23100 1772 2 [.leaf 1848 1772, .leaf 1400 1072]
def B128 : Tree := .split 46200 18272 2 [.leaf 400 272, .leaf 2800 72]
def B127 : Tree := .split 23100 18272 2 [B128, .leaf 15400 10572]
def B125 : Tree := .split 3300 1772 7 [B126, .leaf 462 452, .leaf 7700 672, .leaf 77 45, .leaf 175 97, B127, .leaf 14 12]
def B129 : Tree := .split 3300 2432 2 [.leaf 200 32, .leaf 6600 5732]
def B124 : Tree := .split 660 452 5 [.leaf 50 2, .leaf 100 12, B125, B129, .leaf 25 17]
def B132 : Tree := .split 13860 6524 3 [.leaf 41580 6524, .leaf 27 26, .leaf 20790 13454]
def B131 : Tree := .split 4620 1904 3 [.leaf 13860 1904, B132, .leaf 6930 4214]
def B134 : Tree := .split 9240 4544 2 [.leaf 80 64, .leaf 1680 344]
def B133 : Tree := .split 4620 4544 2 [B134, .leaf 1848 1772]
def B130 : Tree := .split 660 584 7 [.leaf 77 45, .leaf 14 12, B131, .leaf 1155 254, .leaf 462 452, .leaf 35 34, B133]
def B119 : Tree := .split 132 56 5 [.leaf 20 16, B120, .leaf 330 320, B124, B130]
def B137 : Tree := .split 1848 386 2 [.leaf 1232 386, .leaf 112 106]
def B136 : Tree := .split 924 386 2 [B137, .leaf 56 22]
def B139 : Tree := .split 4620 3422 5 [.leaf 175 97, .leaf 25 17, .leaf 350 62, .leaf 700 482, .leaf 50 2]
def B138 : Tree := .split 924 650 5 [.leaf 330 320, .leaf 35 34, .leaf 70 48, B139, .leaf 140 6]
def B135 : Tree := .split 132 122 7 [.leaf 77 45, .leaf 28 2, B136, .leaf 308 210, B138, .leaf 14 12, .leaf 462 452]
def B118 : Tree := .split 66 56 2 [B119, B135]
def B141 : Tree := .split 132 62 2 [.leaf 264 62, .leaf 88 18]
def B145 : Tree := .split 6600 5672 2 [.leaf 13200 5672, .leaf 400 272]
def B144 : Tree := .split 1320 392 5 [.leaf 25 17, .leaf 100 12, .leaf 200 32, .leaf 50 2, B145]
def B148 : Tree := .split 13200 2504 7 [.leaf 14 12, .leaf 23100 15704, .leaf 1680 344, .leaf 35 34, .leaf 2310 2174, .leaf 1540 744, .leaf 5775 854]
def B150 : Tree := .split 39600 7784 3 [.leaf 118800 7784, .leaf 27 26, .leaf 7425 5309]
def B149 : Tree := .split 13200 7784 3 [B150, .leaf 39600 20984, .leaf 2475 2009]
def B151 : Tree := .split 13200 13064 7 [.leaf 1540 744, .leaf 11550 3164, .leaf 14 12, .leaf 3850 2614, .leaf 1680 344, .leaf 35 34, .leaf 2310 2174]
def B147 : Tree := .split 2640 2504 5 [B148, .leaf 4400 744, B149, .leaf 1100 524, B151]
def B146 : Tree := .split 1320 1184 2 [.leaf 80 64, B147]
def B143 : Tree := .split 264 128 5 [.leaf 40 8, B144, .leaf 20 16, .leaf 440 40, B146]
def B156 : Tree := .split 26400 5804 7 [.leaf 61600 5804, .leaf 2310 2174, .leaf 5775 854, .leaf 23100 15704, .leaf 35 34, .leaf 1540 744, .leaf 14 12]
def B158 : Tree := .split 79200 37484 3 [.leaf 237600 37484, .leaf 7425 5309, .leaf 27 26]
def B157 : Tree := .split 26400 11084 3 [.leaf 79200 11084, B158, .leaf 2475 2009]
def B159 : Tree := .split 26400 16364 7 [.leaf 14 12, .leaf 184800 42764, .leaf 2310 2174, .leaf 11550 3164, .leaf 3850 2614, .leaf 35 34, .leaf 1540 744]
def B155 : Tree := .split 5280 524 5 [.leaf 1100 524, B156, B157, B159, .leaf 8800 4044]
def B160 : Tree := .split 5280 3692 5 [.leaf 25 17, .leaf 26400 8972, .leaf 50 2, .leaf 800 332, .leaf 100 12]
def B154 : Tree := .split 1056 524 5 [B155, .leaf 5280 1580, .leaf 20 16, B160, .leaf 160 108]
def B153 : Tree := .split 528 524 2 [B154, .leaf 352 348]
def B152 : Tree := .split 264 260 2 [.leaf 176 84, B153]
def B142 : Tree := .split 132 128 2 [B143, B152]
def B140 : Tree := .split 66 62 2 [B141, B142]
def B65 : Tree := .split 6 2 11 [B66, .leaf 66 8, .leaf 33 14, B76, B87, .leaf 11 10, B104, B116, .leaf 22 6, B118, B140]
def B166 : Tree := .split 6300 184 3 [.leaf 2700 184, .leaf 1350 1084, .leaf 18900 12784]
def B169 : Tree := .split 138600 90904 2 [.leaf 92400 90904, .leaf 80 64]
def B168 : Tree := .split 69300 21604 2 [.leaf 138600 21604, B169]
def B171 : Tree := .split 138600 65704 2 [.leaf 30800 4104, .leaf 80 64]
def B170 : Tree := .split 69300 65704 2 [B171, .leaf 46200 42604]
def B167 : Tree := .split 6300 2704 11 [.leaf 55 9, .leaf 22 6, .leaf 69300 15304, B168, .leaf 1925 954, .leaf 17325 16879, .leaf 34650 5854, .leaf 11 10, .leaf 1540 744, .leaf 770 114, B170]
def B165 : Tree := .split 1260 184 5 [B166, .leaf 6300 1444, B167, .leaf 900 364, .leaf 2100 1024]
def B164 : Tree := .split 180 4 7 [.leaf 21 4, B165, .leaf 126 112, .leaf 14 12, .leaf 630 94, .leaf 1260 904, .leaf 35 34]
def B173 : Tree := .split 1260 484 3 [.leaf 189 106, .leaf 3780 1744, .leaf 135 34]
def B174 : Tree := .split 1260 1024 3 [.leaf 945 79, .leaf 1890 394, .leaf 135 34]
def B172 : Tree := .split 180 124 7 [.leaf 14 12, .leaf 315 304, B173, .leaf 35 34, .leaf 21 4, B174, .leaf 63 7]
def B163 : Tree := .split 60 4 3 [B164, .leaf 45 19, B172]
def B178 : Tree := .split 1680 28 2 [.leaf 1120 28, .leaf 160 108]
def B179 : Tree := .split 1680 868 3 [.leaf 126 112, .leaf 5040 2548, .leaf 63 7]
def B177 : Tree := .split 840 28 2 [B178, B179]
def B176 : Tree := .split 120 28 7 [B177, .leaf 840 148, .leaf 280 268, .leaf 105 73, .leaf 21 4, .leaf 14 12, .leaf 70 48]
def B175 : Tree := .split 60 28 2 [B176, .leaf 40 8]
def B184 : Tree := .split 3600 472 7 [.leaf 1050 472, .leaf 14 12, .leaf 126 112, .leaf 2800 72, .leaf 21 4, .leaf 175 97, .leaf 1400 1072]
def B183 : Tree := .split 1800 472 2 [B184, .leaf 400 272]
def B182 : Tree := .split 900 472 2 [B183, .leaf 1800 1372]
def B186 : Tree := .split 6300 5272 3 [.leaf 675 547, .leaf 4725 2122, .leaf 189 106]
def B185 : Tree := .split 900 772 7 [.leaf 1575 772, .leaf 175 97, .leaf 1050 472, .leaf 63 7, .leaf 21 4, B186, .leaf 14 12]
def B181 : Tree := .split 300 172 3 [.leaf 225 172, B182, B185]
def B180 : Tree := .split 60 52 5 [.leaf 50 2, .leaf 100 12, B181, .leaf 75 7, .leaf 25 17]
def B162 : Tree := .split 12 4 5 [B163, .leaf 20 16, B175, .leaf 15 10, B180]
def B189 : Tree := .split 420 94 3 [.leaf 630 94, .leaf 45 19, .leaf 315 304]
def B190 : Tree := .split 420 262 5 [.leaf 525 262, .leaf 75 7, .leaf 50 2, .leaf 1050 472, .leaf 25 17]
def B188 : Tree := .split 84 10 5 [.leaf 15 10, B189, .leaf 105 73, B190, .leaf 420 346]
def B197 : Tree := .split 110880 84274 3 [.leaf 135 34, .leaf 189 106, .leaf 332640 306034]
def B196 : Tree := .split 36960 10354 3 [.leaf 3168 850, .leaf 45 19, B197]
def B199 : Tree := .split 110880 33874 3 [.leaf 166320 33874, .leaf 135 34, .leaf 189 106]
def B198 : Tree := .split 36960 33874 3 [B199, .leaf 110880 70834, .leaf 45 19]
def B195 : Tree := .split 3360 274 11 [.leaf 11 10, .leaf 2464 1170, .leaf 55 9, B196, .leaf 3080 1394, .leaf 44 2, .leaf 88 18, .leaf 1232 386, .leaf 22 6, .leaf 7392 946, B198]
def B200 : Tree := .split 3360 946 11 [.leaf 7392 946, .leaf 18480 4306, .leaf 11 10, .leaf 2464 1170, .leaf 36960 14386, .leaf 9240 8506, .leaf 12320 8786, .leaf 44 2, .leaf 88 18, .leaf 1232 386, .leaf 22 6]
def B203 : Tree := .split 50400 6322 11 [.leaf 554400 6322, .leaf 22 6, .leaf 2464 1170, .leaf 44 2, .leaf 7392 946, .leaf 550 372, .leaf 88 18, .leaf 275 247, .leaf 3168 850, .leaf 1232 386, .leaf 11 10]
def B204 : Tree := .split 50400 39922 3 [.leaf 4725 2122, .leaf 675 547, .leaf 189 106]
def B202 : Tree := .split 16800 6322 3 [B203, .leaf 225 172, B204]
def B201 : Tree := .split 3360 2962 5 [.leaf 16800 2962, B202, .leaf 75 7, .leaf 25 17, .leaf 50 2]
def B194 : Tree := .split 672 274 5 [B195, B200, .leaf 3360 1618, .leaf 15 10, B201]
def B193 : Tree := .split 336 274 2 [B194, .leaf 224 162]
def B192 : Tree := .split 168 106 2 [.leaf 112 106, B193]
def B191 : Tree := .split 84 22 2 [.leaf 56 22, B192]
def B206 : Tree := .split 420 202 5 [.leaf 50 2, .leaf 175 97, .leaf 25 17, .leaf 350 62, .leaf 75 7]
def B205 : Tree := .split 84 34 5 [.leaf 35 34, .leaf 70 48, B206, .leaf 140 6, .leaf 15 10]
def B207 : Tree := .split 84 70 3 [.leaf 63 7, .leaf 252 154, .leaf 126 112]
def B187 : Tree := .split 12 10 7 [B188, B191, B205, .leaf 21 4, .leaf 28 2, B207, .leaf 14 12]
def B161 : Tree := .split 6 4 2 [B162, B187]
def B2 : Tree := .split 2 0 3 [B3, B65, B161]
def B213 : Tree := .split 600 487 2 [.leaf 16 7, .leaf 1200 1087]
def B212 : Tree := .split 300 187 2 [.leaf 600 187, B213]
def B211 : Tree := .split 150 37 2 [.leaf 300 37, B212]
def B216 : Tree := .split 3150 547 3 [.leaf 675 547, .leaf 189 106, .leaf 4725 2122]
def B217 : Tree := .split 3150 1447 3 [.leaf 9450 1447, .leaf 675 547, .leaf 378 187]
def B215 : Tree := .split 450 97 7 [.leaf 175 97, B216, .leaf 3150 997, B217, .leaf 63 7, .leaf 1575 772, .leaf 21 4]
def B214 : Tree := .split 150 97 3 [B215, .leaf 450 247, .leaf 225 172]
def B210 : Tree := .split 30 7 5 [.leaf 75 7, B211, .leaf 25 17, B214, .leaf 150 127]
def B221 : Tree := .split 240 223 2 [.leaf 32 31, .leaf 480 463]
def B220 : Tree := .split 120 103 2 [.leaf 16 7, B221]
def B219 : Tree := .split 60 43 2 [.leaf 120 43, B220]
def B218 : Tree := .split 30 13 2 [.leaf 60 13, B219]
def B224 : Tree := .split 270 79 7 [.leaf 945 79, .leaf 35 34, .leaf 315 304, .leaf 63 7, .leaf 21 4, .leaf 189 106, .leaf 378 187]
def B223 : Tree := .split 90 79 3 [B224, .leaf 135 34, .leaf 270 259]
def B222 : Tree := .split 30 19 3 [.leaf 45 19, .leaf 90 49, B223]
def B209 : Tree := .split 6 1 5 [.leaf 30 1, B210, B218, B222, .leaf 15 10]
def B228 : Tree := .split 48 15 2 [.leaf 96 15, .leaf 32 31]
def B227 : Tree := .split 24 15 2 [B228, .leaf 16 7]
def B226 : Tree := .split 12 3 2 [.leaf 24 3, B227]
def B225 : Tree := .split 6 3 2 [B226, .leaf 12 9]
def B232 : Tree := .split 72 23 2 [.leaf 16 7, .leaf 144 95]
def B231 : Tree := .split 36 23 2 [B232, .leaf 72 59]
def B230 : Tree := .split 18 5 2 [.leaf 36 5, B231]
def B236 : Tree := .split 216 143 2 [.leaf 432 143, .leaf 16 7]
def B235 : Tree := .split 108 35 2 [.leaf 216 35, B236]
def B234 : Tree := .split 54 35 2 [B235, .leaf 108 89]
def B233 : Tree := .split 18 17 3 [.leaf 54 17, B234, .leaf 27 26]
def B229 : Tree := .split 6 5 3 [B230, .leaf 18 11, B233]
def B208 : Tree := .split 2 1 3 [B209, B225, B229]
def B1 : Tree := .split 1 0 2 [B2, B208]

end Zhang

/- Zhang/CheckA.lean -/
namespace Zhang
open Covering

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem shapeA : A1.counts = (232, 659) := by decide +kernel

/-- Kernel reduction checks all branches from the integer root class. -/
theorem certificateA : Tree.check witnessA 13 1 0 A1 = true := by
  decide +kernel

theorem coverageA : Covers witnessA := Tree.root_covers certificateA

end Zhang

/- Zhang/CheckB.lean -/
namespace Zhang
open Covering

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem shapeB : B1.counts = (236, 675) := by decide +kernel

/-- Kernel reduction checks all branches from the integer root class. -/
theorem certificateB : Tree.check witnessB 13 1 0 B1 = true := by
  decide +kernel

theorem coverageB : Covers witnessB := Tree.root_covers certificateB

end Zhang

/- Zhang/Main.lean -/
/-! No optimization, search history or unverified period calculation is assumed. -/
namespace Zhang
open Covering

theorem positiveA : ∀ c ∈ witnessA, 0 < c.1 :=
  fun c h => Nat.lt_of_lt_of_le (by decide : 0 < 2) (boundsA c h).1

theorem positiveB : ∀ c ∈ witnessB, 0 < c.1 :=
  fun c h => Nat.lt_of_lt_of_le (by decide : 0 < 2) (boundsB c h).1

theorem realizesA : Realizes witnessA 11 1663200 :=
  ⟨⟨⟨positiveA, distinctA, coverageA⟩, boundsA⟩, minimumA, lcmA⟩

theorem realizesB : Realizes witnessB 11 1663200 :=
  ⟨⟨⟨positiveB, distinctB, coverageB⟩, boundsB⟩, minimumB, lcmB⟩

theorem allIntegersA (x : Int) :
    ∃ c ∈ witnessA, ∃ k : Int, x = c.2 + (c.1 : Int) * k :=
  (explicit_realization realizesA).2.2.2.2.1 x

theorem allIntegersB (x : Int) :
    ∃ c ∈ witnessB, ∃ k : Int, x = c.2 + (c.1 : Int) * k :=
  (explicit_realization realizesB).2.2.2.2.1 x

theorem periodA :
    0 < 1663200 ∧ CommonPeriod witnessA 1663200 ∧
    ∀ p : Nat, 0 < p → CommonPeriod witnessA p → 1663200 ≤ p :=
  least_common_period witnessA lcmA (by decide)

theorem periodB :
    0 < 1663200 ∧ CommonPeriod witnessB 1663200 ∧
    ∀ p : Nat, 0 < p → CommonPeriod witnessB p → 1663200 ≤ p :=
  least_common_period witnessB lcmB (by decide)

/-- Finite witness conditions with explicit integer arithmetic progressions.
The last line characterizes the LCM among all natural common multiples. -/
def Explicit (s : List (Nat × Int)) : Prop :=
  s.length = 278 ∧ (∀ c ∈ s, 0 < c.1) ∧ (s.map Prod.fst).Nodup ∧
  (∀ c ∈ s, 2 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < (c.1 : Int)) ∧
  (11 ∈ s.map Prod.fst ∧ ∀ c ∈ s, 11 ≤ c.1) ∧
  (∀ x : Int, ∃ c ∈ s, ∃ k : Int, x = c.2 + (c.1 : Int) * k) ∧
  (∀ n : Nat, 1663200 ∣ n ↔ ∀ c ∈ s, c.1 ∣ n)

theorem explicitA : Explicit witnessA := ⟨lengthA, explicit_realization realizesA⟩
theorem explicitB : Explicit witnessB := ⟨lengthB, explicit_realization realizesB⟩

theorem not_conjecture1_A : ¬ Conjecture1 := (refutation realizesA).2.2.2
theorem not_conjecture1_B : ¬ Conjecture1 := (refutation realizesB).2.2.2

/-- Two concrete systems and the disproof, in both formulations of the minimum. -/
theorem full_counterexample :
    Explicit witnessA ∧ Explicit witnessB ∧ witnessA ≠ witnessB ∧
    Realizes witnessA 11 1663200 ∧ Realizes witnessB 11 1663200 ∧
    LminLE 11 1663200 ∧ 1663200 < 3326400 ∧
    ¬ IsLmin 11 3326400 ∧ ¬ Conjecture1 ∧
    ¬ (Lmin 8 = finiteValue 20160 ∧ Lmin 9 = finiteValue 75600 ∧
       Lmin 10 = finiteValue 302400 ∧ Lmin 11 = finiteValue 3326400) := by
  obtain ⟨upper, lt, fourth, neg⟩ := refutation realizesA
  exact ⟨explicitA, explicitB, witnesses_differ, realizesA, realizesB,
    upper, lt, fourth, neg, not_four_equalities realizesB⟩

end Zhang

/- Zhang/PointsA.lean -/
set_option Elab.async false
namespace Zhang
open Covering

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

/-- Rows of A forced by points of multiplicity one. -/
def coreA : System :=
  witnessA.filter fun c => !([21600, 37800, 51975, 103950, 118800, 207900, 415800, 831600, 1663200] : List Nat).contains c.1

def u : Row := (21600, 19068)
def v : Row := (37800, 8268)
def subU : System := u :: coreA
def subV : System := v :: coreA

def pointsA : List Int :=
  [ 98, 33, 124, 85, 23, 29, 16, 4, 50, 27,
    192, 53, 30, 1, 63, 14, 349, 5, 128, 438,
    266, 19, 132, 52, 233, 284, 22, 13, 322, 74,
    118, 59, 157, 122, 464, 126, 722, 49, 15, 308,
    1212, 388, 89, 20, 330, 163, 238, 38, 169, 286,
    239, 427, 444, 1548, 1280, 150, 97, 260, 0, 484,
    374, 632, 510, 35, 500, 162, 397, 158, 24, 658,
    326, 1069, 3272, 828, 4524, 440, 37, 518, 619, 650,
    234, 762, 2108, 960, 1699, 4844, 878, 4272, 346, 1007,
    920, 1597, 914, 463, 2198, 1884, 262, 1124, 840, 3122,
    5148, 44, 1387, 7484, 4504, 200, 498, 547, 2082, 1182,
    3564, 12684, 884, 12540, 332, 8732, 988, 15324, 3668, 10264,
    686, 79, 5366, 1746, 3622, 5084, 7680, 63224, 2268, 11804,
    16586, 9487, 4082, 904, 764, 6484, 9138, 2472, 2940, 5498,
    2418, 13064, 772, 22904, 2072, 12104, 2444, 4972, 1772, 17404,
    97204, 5828, 17724, 3180, 24124, 21084, 10532, 32204, 75000, 3132,
    3634, 301484, 26364, 2744, 184, 50844, 11272, 24308, 3426, 10354,
    997, 57900, 52472, 11698, 30684, 18972, 66, 5524, 52664, 9704,
    6960, 6072, 924, 44744, 10388, 11572, 58866, 15662, 7588, 6860,
    71772, 18210, 53628, 58604, 746, 2604, 30548, 1444, 5732, 11144,
    23388, 946, 48932, 10200, 8372, 4424, 52320, 21672, 21644, 17746,
    10897, 13506, 15932, 16668, 22080, 35772, 39378, 26264, 14520, 21106,
    295548, 45272, 15764, 116684, 8220, 41372, 4988, 31650, 2962, 34204,
    4306, 69484, 22532, 6524, 6322, 15704, 41948, 52572, 35372, 78908,
    9062, 22764, 218984, 16530, 40504, 14386, 65704, 34244, 135004, 152828,
    13308, 70834, 68732, 190604, 113298, 15304, 1056972, 11084, 33874, 100184,
    15548, 21604, 134268, 33420, 42764, 750284, 90904, 124594, 409522 ]

private theorem blockA0 : checkPointsAux witnessA
    ((coreA.drop 0).take 22) ((pointsA.drop 0).take 22) = true := by
  decide +kernel

private theorem blockA22 : checkPointsAux witnessA
    ((coreA.drop 22).take 22) ((pointsA.drop 22).take 22) = true := by
  decide +kernel

private theorem blockA44 : checkPointsAux witnessA
    ((coreA.drop 44).take 22) ((pointsA.drop 44).take 22) = true := by
  decide +kernel

private theorem blockA66 : checkPointsAux witnessA
    ((coreA.drop 66).take 22) ((pointsA.drop 66).take 22) = true := by
  decide +kernel

private theorem blockA88 : checkPointsAux witnessA
    ((coreA.drop 88).take 22) ((pointsA.drop 88).take 22) = true := by
  decide +kernel

private theorem blockA110 : checkPointsAux witnessA
    ((coreA.drop 110).take 22) ((pointsA.drop 110).take 22) = true := by
  decide +kernel

private theorem blockA132 : checkPointsAux witnessA
    ((coreA.drop 132).take 22) ((pointsA.drop 132).take 22) = true := by
  decide +kernel

private theorem blockA154 : checkPointsAux witnessA
    ((coreA.drop 154).take 22) ((pointsA.drop 154).take 22) = true := by
  decide +kernel

private theorem blockA176 : checkPointsAux witnessA
    ((coreA.drop 176).take 22) ((pointsA.drop 176).take 22) = true := by
  decide +kernel

private theorem blockA198 : checkPointsAux witnessA
    ((coreA.drop 198).take 22) ((pointsA.drop 198).take 22) = true := by
  decide +kernel

private theorem blockA220 : checkPointsAux witnessA
    ((coreA.drop 220).take 22) ((pointsA.drop 220).take 22) = true := by
  decide +kernel

private theorem blockA242 : checkPointsAux witnessA
    ((coreA.drop 242).take 22) ((pointsA.drop 242).take 22) = true := by
  decide +kernel

private theorem blockA264 : checkPointsAux witnessA
    ((coreA.drop 264).take 22) ((pointsA.drop 264).take 22) = true := by
  decide +kernel

theorem core_checked : checkPointsAux witnessA coreA pointsA = true :=
  (appendCheck blockA0
    (appendCheck blockA22
    (appendCheck blockA44
    (appendCheck blockA66
    (appendCheck blockA88
    (appendCheck blockA110
    (appendCheck blockA132
    (appendCheck blockA154
    (appendCheck blockA176
    (appendCheck blockA198
    (appendCheck blockA220
    (appendCheck blockA242
    blockA264))))))))))))

theorem pair_only : ∀ c ∈ witnessA, ((c.1 : Int) ∣ 235068 - c.2) → c = u ∨ c = v := by
  decide +kernel

end Zhang

/- Zhang/PointsB.lean -/
set_option Elab.async false
namespace Zhang
open Covering

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def pointsB : List Int :=
  [ 98, 33, 124, 85, 23, 29, 16, 4, 50, 27,
    192, 53, 30, 1, 63, 14, 349, 5, 128, 438,
    266, 19, 132, 52, 233, 284, 22, 13, 322, 74,
    118, 59, 157, 122, 464, 126, 722, 49, 15, 308,
    1212, 388, 89, 20, 330, 163, 238, 38, 169, 286,
    239, 427, 444, 1548, 1280, 150, 97, 260, 0, 484,
    374, 632, 510, 35, 500, 162, 397, 158, 24, 658,
    326, 1069, 3272, 828, 4524, 440, 37, 518, 619, 650,
    234, 762, 2108, 960, 1699, 4844, 878, 4272, 346, 1007,
    920, 1597, 914, 463, 2198, 1884, 262, 1124, 840, 3122,
    5148, 44, 1387, 7484, 4504, 200, 498, 547, 2082, 1182,
    3564, 12684, 884, 12540, 332, 8732, 988, 15324, 3668, 10264,
    686, 79, 5366, 1746, 3622, 5084, 7680, 63224, 2268, 11804,
    16586, 9487, 4082, 904, 764, 6484, 9138, 2472, 2940, 5498,
    2418, 13064, 772, 22904, 2072, 12104, 2444, 4972, 1772, 17404,
    97204, 5828, 17724, 3180, 24124, 21084, 10532, 32204, 3720, 3132,
    3634, 34184, 26364, 2744, 184, 57900, 11272, 24308, 3426, 50674,
    997, 10354, 52472, 11698, 30684, 18972, 66, 5524, 52664, 9704,
    13506, 6072, 924, 44744, 10388, 11572, 58866, 15662, 7588, 6860,
    71772, 18210, 53628, 58604, 746, 2604, 30548, 1444, 5732, 11144,
    23388, 946, 116684, 10200, 8372, 4424, 52320, 21672, 21644, 17746,
    10897, 41948, 15932, 16668, 22080, 35772, 39378, 26264, 14520, 21106,
    295548, 45272, 15764, 68732, 8220, 41372, 4988, 31650, 2962, 34204,
    4306, 69484, 22532, 34244, 149772, 50844, 15704, 33420, 52572, 35372,
    78908, 9062, 22764, 65704, 16530, 40504, 14386, 6960, 100184, 6524,
    135004, 152828, 134268, 173280, 15548, 48932, 190604, 239340, 15304, 13308,
    11084, 184620, 90904, 90120, 70834, 7784, 21604, 114108, 33874, 42764,
    48540, 750284, 214860, 306034, 339600, 6322, 547500, 394572 ]

private theorem blockB0 : checkPointsAux witnessB
    ((witnessB.drop 0).take 22) ((pointsB.drop 0).take 22) = true := by
  decide +kernel

private theorem blockB22 : checkPointsAux witnessB
    ((witnessB.drop 22).take 22) ((pointsB.drop 22).take 22) = true := by
  decide +kernel

private theorem blockB44 : checkPointsAux witnessB
    ((witnessB.drop 44).take 22) ((pointsB.drop 44).take 22) = true := by
  decide +kernel

private theorem blockB66 : checkPointsAux witnessB
    ((witnessB.drop 66).take 22) ((pointsB.drop 66).take 22) = true := by
  decide +kernel

private theorem blockB88 : checkPointsAux witnessB
    ((witnessB.drop 88).take 22) ((pointsB.drop 88).take 22) = true := by
  decide +kernel

private theorem blockB110 : checkPointsAux witnessB
    ((witnessB.drop 110).take 22) ((pointsB.drop 110).take 22) = true := by
  decide +kernel

private theorem blockB132 : checkPointsAux witnessB
    ((witnessB.drop 132).take 22) ((pointsB.drop 132).take 22) = true := by
  decide +kernel

private theorem blockB154 : checkPointsAux witnessB
    ((witnessB.drop 154).take 22) ((pointsB.drop 154).take 22) = true := by
  decide +kernel

private theorem blockB176 : checkPointsAux witnessB
    ((witnessB.drop 176).take 22) ((pointsB.drop 176).take 22) = true := by
  decide +kernel

private theorem blockB198 : checkPointsAux witnessB
    ((witnessB.drop 198).take 22) ((pointsB.drop 198).take 22) = true := by
  decide +kernel

private theorem blockB220 : checkPointsAux witnessB
    ((witnessB.drop 220).take 22) ((pointsB.drop 220).take 22) = true := by
  decide +kernel

private theorem blockB242 : checkPointsAux witnessB
    ((witnessB.drop 242).take 22) ((pointsB.drop 242).take 22) = true := by
  decide +kernel

private theorem blockB264 : checkPointsAux witnessB
    ((witnessB.drop 264).take 22) ((pointsB.drop 264).take 22) = true := by
  decide +kernel

theorem private_checked : checkPrivatePoints witnessB pointsB = true :=
  (appendCheck blockB0
    (appendCheck blockB22
    (appendCheck blockB44
    (appendCheck blockB66
    (appendCheck blockB88
    (appendCheck blockB110
    (appendCheck blockB132
    (appendCheck blockB154
    (appendCheck blockB176
    (appendCheck blockB198
    (appendCheck blockB220
    (appendCheck blockB242
    blockB264))))))))))))

theorem b_irredundant : Irredundant witnessB :=
  private_implies_irredundant (checkPrivatePoints_sound private_checked)

end Zhang

/- Zhang/Subcovers.lean -/
/-! Inclusion-minimal subfamilies. The alternative tree shares every
unchanged subtree of A. The leaf 83868 mod 151200 has two possible owners. -/
namespace Zhang
open Covering

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def A41alt : Tree := .split 50400 33468 3 [.leaf 864 636, .leaf 37800 8268, .leaf 151200 134268]
def A40alt : Tree := .split 10080 3228 5 [.leaf 5600 3228, .leaf 50400 13308, .leaf 7200 1788, A41alt, .leaf 12600 5748]
def A39alt : Tree := .split 3360 3228 3 [A40alt, .leaf 10080 6588, .leaf 504 372]
def A38alt : Tree := .split 480 348 7 [.leaf 14 12, .leaf 280 268, .leaf 70 48, .leaf 560 108, .leaf 1120 28, .leaf 42 18, A39alt]
def A37alt : Tree := .split 240 108 2 [.leaf 160 108, A38alt]
def A16alt : Tree := .split 48 12 5 [A17, A27, A37alt, .leaf 20 16, A42]
def A15alt : Tree := .split 24 12 2 [A16alt, .leaf 48 36]
def A4alt : Tree := .split 12 0 2 [A5, A15alt]
def A3alt : Tree := .split 6 0 2 [A4alt, A50]
def A2alt : Tree := .split 2 0 3 [A3alt, A63, A157]
def A1alt : Tree := .split 1 0 2 [A2alt, A204]

theorem certU : Tree.check subU 13 1 0 A1 = true := by decide +kernel
theorem certV : Tree.check subV 13 1 0 A1alt = true := by decide +kernel

theorem coverU : Covers subU := Tree.root_covers certU
theorem coverV : Covers subV := Tree.root_covers certV

/-- Inclusion of sets of rows, independent of list order. -/
def Inside (t s : System) : Prop := ∀ c ∈ t, c ∈ s

theorem liftCover {s t : System} (sub : Inside t s) (h : Covers t) : Covers s := by
  intro x
  obtain ⟨c, hc, hit⟩ := h x
  exact ⟨c, sub c hc, hit⟩

theorem core_in_A : Inside coreA witnessA := by
  intro c hc
  exact (List.mem_filter.mp hc).1

theorem addRow {a : Row} {t s : System} (ha : a ∈ s) (h : Inside t s) :
    Inside (a :: t) s := by
  intro c hc
  rcases List.mem_cons.mp hc with eq | ht
  · exact eq.symm ▸ ha
  · exact h c ht

theorem inU : Inside subU witnessA := addRow (by decide +kernel : u ∈ witnessA) core_in_A
theorem inV : Inside subV witnessA := addRow (by decide +kernel : v ∈ witnessA) core_in_A

theorem subcover_iff {t : System} (sub : Inside t witnessA) :
    Covers t ↔ Inside subU t ∨ Inside subV t := by
  constructor
  · intro cov
    have forced : Inside coreA t := by
      intro c hc
      obtain ⟨x, _, uniq⟩ := checkPointsAux_sound core_checked c hc
      obtain ⟨a, ha, hit⟩ := cov x
      exact (uniq a (sub a ha) hit) ▸ ha
    obtain ⟨a, ha, hit⟩ := cov 235068
    rcases pair_only a (sub a ha) hit with eq | eq
    · exact .inl (addRow (eq ▸ ha : u ∈ t) forced)
    · exact .inr (addRow (eq ▸ ha : v ∈ t) forced)
  · rintro (hu | hv)
    · exact liftCover hu coverU
    · exact liftCover hv coverV

theorem incomparable : ¬ Inside subU subV ∧ ¬ Inside subV subU := by
  constructor
  · exact fun h => (by decide +kernel : u ∉ subV) (h u (List.mem_cons_self ..))
  · exact fun h => (by decide +kernel : v ∉ subU) (h v (List.mem_cons_self ..))

theorem irrU : Irredundant subU := by
  rintro t st ⟨c, hc, miss⟩ cov
  rcases (subcover_iff (t := t) (fun a ha => inU a (st a ha))).mp cov with h | h
  · exact miss (h c hc)
  · exact incomparable.2 (fun a ha => st a (h a ha))

theorem irrV : Irredundant subV := by
  rintro t st ⟨c, hc, miss⟩ cov
  rcases (subcover_iff (t := t) (fun a ha => inV a (st a ha))).mp cov with h | h
  · exact incomparable.1 (fun a ha => st a (h a ha))
  · exact miss (h c hc)

theorem minimal_reverse {s t : System} (h : Irredundant s)
    (sub : Inside t s) (cov : Covers t) : Inside s t := by
  intro c hc
  by_cases mem : c ∈ t
  · exact mem
  · exact (h t sub ⟨c, hc, mem⟩ cov).elim

theorem exactly_two (t : System) (sub : Inside t witnessA)
    (cov : Covers t) (irr : Irredundant t) :
    (Inside subU t ∧ Inside t subU) ∨ (Inside subV t ∧ Inside t subV) := by
  rcases (subcover_iff sub).mp cov with h | h
  · exact .inl ⟨h, minimal_reverse irr h coverU⟩
  · exact .inr ⟨h, minimal_reverse irr h coverV⟩

theorem realize_sub {t : System} (sub : Inside t witnessA) (cov : Covers t)
    (nd : (t.map Prod.fst).Nodup) (att : 11 ∈ t.map Prod.fst)
    (lc : moduliLCM t = 1663200) : Realizes t 11 1663200 :=
  ⟨⟨⟨fun c hc => positiveA c (sub c hc), nd, cov⟩, fun c hc => boundsA c (sub c hc)⟩,
    ⟨att, fun c hc => minimumA.2 c (sub c hc)⟩, lc⟩

theorem realizationU : Realizes subU 11 1663200 :=
  realize_sub inU coverU (by decide +kernel) (by decide +kernel) (by rfl)
theorem realizationV : Realizes subV 11 1663200 :=
  realize_sub inV coverV (by decide +kernel) (by decide +kernel) (by rfl)

/-- Classification up to equality of sets of rows, with all numerical assertions. -/
theorem subcover_classification :
    Irredundant witnessB ∧ Inside subU witnessA ∧ Inside subV witnessA ∧
    (¬ Inside subU subV ∧ ¬ Inside subV subU) ∧
    subU.length = 270 ∧ subV.length = 270 ∧
    Realizes subU 11 1663200 ∧ Realizes subV 11 1663200 ∧
    Irredundant subU ∧ Irredundant subV ∧
    ∀ t, Inside t witnessA → Covers t → Irredundant t →
      (Inside subU t ∧ Inside t subU) ∨ (Inside subV t ∧ Inside t subV) :=
  ⟨b_irredundant, inU, inV, incomparable, rfl, rfl, realizationU, realizationV,
    irrU, irrV, exactly_two⟩

end Zhang

/- Zhang/Projection.lean -/
/-! Reduction of individual congruences from period p*K to K.
No assumption is made that selecting one of two projected classes preserves a cover. -/
namespace Zhang.Projection

/-- Primality expressed by positive divisors, using only the standard library. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ t : Nat, t ∣ p → t = 1 ∨ t = p

/-- Integer Bézout coefficients by Euclidean induction on natural moduli. -/
theorem bezout (d K : Nat) :
    ∃ a b : Int, (Nat.gcd d K : Int) = (d : Int) * a + (K : Int) * b := by
  induction d, K using Nat.gcd.induction with
  | H0 K => exact ⟨0, 1, by simp⟩
  | H1 d K _ ih =>
    obtain ⟨a, b, eq⟩ := ih
    refine ⟨b - (K / d : Nat) * a, a, ?_⟩
    have divEq := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div K d)
    simp only [Int.natCast_add, Int.natCast_mul] at divEq
    have mulEq := congrArg (fun x : Int => x * a) divEq
    simp only [Int.add_mul, Int.mul_assoc] at mulEq
    rw [Nat.gcd_rec, eq, Int.mul_sub]
    rw [← mulEq, ← Int.add_assoc, Int.add_right_comm, Int.sub_add_cancel, Int.add_comm]

/-- A position y modulo K has a representative in the class r modulo d
exactly when it belongs to the class r modulo gcd(d,K). -/
theorem image_iff (d K : Nat) (r y : Int) :
    (∃ x : Int, (d : Int) ∣ x - r ∧ (K : Int) ∣ x - y) ↔
      (Nat.gcd d K : Int) ∣ y - r := by
  constructor
  · rintro ⟨x, hd, hK⟩
    have left := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d K)) hd
    have right := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d K)) hK
    rw [show y - r = (x - r) - (x - y) by
      rw [Int.sub_sub, Int.add_comm, ← Int.sub_sub, Int.sub_sub_self]]
    exact Int.dvd_sub left right
  · rintro ⟨t, ht⟩
    obtain ⟨a, b, eq⟩ := bezout d K
    rw [eq, Int.add_mul, Int.mul_assoc, Int.mul_assoc] at ht
    refine ⟨r + (d : Int) * (a * t), ⟨a * t, ?_⟩, ⟨-(b * t), ?_⟩⟩
    · rw [Int.add_comm, Int.add_sub_cancel]
    · have yEq : y = r + (d : Int) * (a * t) + (K : Int) * (b * t) := by
        rw [Int.add_assoc, ← ht, Int.add_comm, Int.sub_add_cancel]
      rw [yEq, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_add,
        ← Int.add_assoc, Int.add_right_neg, Int.zero_add]

/-- Equivalent remainder formulation, with the representative reduced modulo e. -/
theorem image_remainder (d K : Nat) (r y : Int) :
    (∃ x : Int, (d : Int) ∣ x - r ∧ (K : Int) ∣ x - y) ↔
      y % (Nat.gcd d K : Int) = r % (Nat.gcd d K : Int) :=
  (image_iff d K r y).trans
    (Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm)

/-- The only possible source labels of e are e and p*e.
In fact d divides p*gcd(d,K), so its quotient by the gcd divides p. -/
theorem source_labels {d p K e : Nat} (hp : IsPrime p) (hK : 0 < K)
    (hd : d ∣ p * K) (he : Nat.gcd d K = e) : d = e ∨ d = p * e := by
  have pos : 0 < e := he ▸ Nat.gcd_pos_of_pos_right d hK
  have divides : e ∣ d := he ▸ Nat.gcd_dvd_left d K
  have bound : d ∣ p * e := by
    rw [← he]
    exact Nat.dvd_mul_gcd_iff_dvd_mul.mpr hd
  obtain ⟨t, ht⟩ := divides
  rw [ht, Nat.mul_comm p e] at bound
  rcases hp.2 t (Nat.dvd_of_mul_dvd_mul_left pos bound) with one | prime
  · left
    rw [ht, one, Nat.mul_one]
  · right
    rw [ht, prime, Nat.mul_comm]

theorem projected_modulus {d p K : Nat} (hp : IsPrime p) (hK : 0 < K)
    (hd : d ∣ p * K) : Nat.gcd d K = d ∨ Nat.gcd d K = d / p := by
  rcases source_labels hp hK hd rfl with same | extra
  · exact Or.inl same.symm
  · right
    have pos : 0 < p := Nat.lt_trans (by decide : 0 < 1) hp.1
    exact (Nat.mul_div_cancel_left (Nat.gcd d K) pos).symm.trans
      (congrArg (fun n : Nat => n / p) extra.symm)

/-- The second label occurs exactly if e already contains the full p-part
of K, expressed without valuations by p*e not dividing K. -/
theorem second_label_iff {p K e : Nat} (hp : IsPrime p) (hK : 0 < K)
    (he : e ∣ K) : Nat.gcd (p * e) K = e ↔ ¬ p * e ∣ K := by
  have pos := Nat.pos_of_dvd_of_pos he hK
  constructor
  · intro projected divides
    have eq := projected.symm.trans (Nat.gcd_eq_left_iff_dvd.mpr divides)
    have lt := Nat.mul_lt_mul_of_pos_right hp.1 pos
    rw [Nat.one_mul] at lt
    exact (Nat.ne_of_lt lt) eq
  · intro absent
    have hd := Nat.mul_dvd_mul_left p he
    rcases source_labels hp hK hd rfl with same | extra
    · exact (absent (Nat.gcd_eq_left_iff_dvd.mp same.symm)).elim
    · exact (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (by decide : 0 < 1) hp.1) extra).symm

/-- A function supplies one residue for each chosen modulus. The predicate
'used' permits missing labels. Existential membership merges duplicate images. -/
def Available (p K m e : Nat) (used : Nat → Prop) (res : Nat → Int) (a : Int) : Prop :=
  m ≤ e ∧ ∃ d : Nat, used d ∧ d ∣ p * K ∧ Nat.gcd d K = e ∧ a = res d % (e : Int)

theorem at_most_two {p K m e : Nat} (hp : IsPrime p) (hK : 0 < K)
    (used : Nat → Prop) (res : Nat → Int) :
    ∀ a : Int, Available p K m e used res a →
      a = res e % (e : Int) ∨ a = res (p * e) % (e : Int) := by
  rintro a ⟨_, d, _, hd, he, ha⟩
  rcases source_labels hp hK hd he with same | extra
  · exact Or.inl (same ▸ ha)
  · exact Or.inr (extra ▸ ha)

/-- For a full source each eligible target divisor occurs via d=e. -/
theorem full_source {p K m e : Nat} (used : Nat → Prop) (res : Nat → Int)
    (full : ∀ d : Nat, m ≤ d → d ∣ p * K → used d) (eligible : m ≤ e) (he : e ∣ K) :
    Available p K m e used res (res e % (e : Int)) := by
  have hd := Nat.dvd_trans he (Nat.dvd_mul_left K p)
  exact ⟨eligible, e, full e eligible hd, hd, Nat.gcd_eq_left_iff_dvd.mpr he, rfl⟩

/-- Put K=P/p. A source is given by a selection predicate and an integer residue
function, so it chooses at most one class per divisor. The conclusion combines
the image description, the two-label bound and the full-source guarantee. -/
theorem prime_projection {P p m : Nat} (hP : 0 < P) (hp : IsPrime p)
    (divides : p ∣ P) (hm : 2 ≤ m)
    (used : Nat → Prop) (res : Nat → Int) :
    let K := P / p
    (∀ d : Nat, d ∣ P → ∀ y : Int,
      (∃ x : Int, (d : Int) ∣ x - res d ∧ (K : Int) ∣ x - y) ↔
        y % (Nat.gcd d K : Int) = res d % (Nat.gcd d K : Int)) ∧
    (∀ e : Nat, ∀ a : Int, Available p K m e used res a →
      (0 ≤ a ∧ a < (e : Int)) ∧
      (a = res e % (e : Int) ∨ a = res (p * e) % (e : Int))) ∧
    ((∀ d : Nat, m ≤ d → d ∣ P → used d) →
      ∀ e : Nat, m ≤ e → e ∣ K → Available p K m e used res (res e % (e : Int))) := by
  let K := P / p
  have eq : p * K = P := Nat.mul_div_cancel' divides
  have hK : 0 < K := Nat.pos_of_dvd_of_pos (eq ▸ Nat.dvd_mul_left K p) hP
  refine ⟨fun d _ y => image_remainder d K (res d) y, ?_, ?_⟩
  · intro e a ha
    have ep : 0 < (e : Int) :=
      Int.natCast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hm ha.1))
    refine ⟨?_, at_most_two hp hK used res a ha⟩
    obtain ⟨_, d, _, _, _, h⟩ := ha
    rw [h]
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt ep), Int.emod_lt_of_pos _ ep⟩
  · intro full e lower he
    exact full_source used res (fun d lo hd => full d lo (eq ▸ hd)) lower he

/-- Primality for the halving case. -/
theorem two_prime : IsPrime 2 := by
  refine ⟨by decide, ?_⟩
  intro t h
  have le := Nat.le_of_dvd (by decide : 0 < 2) h
  have pos := Nat.pos_of_dvd_of_pos h (by decide : 0 < 2)
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ lt) pos)
  · exact Or.inr eq

end Zhang.Projection

/- Zhang/Tail.lean -/
/-! Exact tail completion for arbitrary residual positions.
Use the distinct free moduli as F, and the uncovered positions in one period
as U, both without repetition. The inequalities in fact hold counting positions
and available slots with multiplicity as well. -/

namespace Zhang.Tail

abbrev Rows := List (Nat × Nat)

def hit (a : Nat × Nat) (x : Nat) : Bool := x % a.1 == a.2

def covered (s : Rows) (x : Nat) : Bool := s.any (fun a => hit a x)

def count (U : List Nat) (p : Nat → Bool) : Nat := (U.filter p).length

def value (U : List Nat) (s : Rows) : Nat := count U (covered s)

def Legal (s : Rows) : Prop := ∀ a ∈ s, a.2 < a.1

def Full (F : List Nat) (s : Rows) : Prop :=
  Legal s ∧ (s.map Prod.fst).Perm F

/-- D is the multiset of unused slots. A permutation prevents reuse of
a modulus when F has no duplicates. -/
def Selection (U F : List Nat) (s : Rows) : Prop :=
  Legal s ∧ (∀ a ∈ s, 2 ≤ count U (hit a)) ∧
  ∃ D : List Nat, (s.map Prod.fst ++ D).Perm F

private theorem or_bound (U : List Nat) (p q : Nat → Bool) :
    count U (fun x => p x || q x) ≤ count U p + count U q := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    unfold count at *
    cases hp : p a <;> cases hq : q a <;>
      simp only [List.filter_cons, hp, hq, Bool.or_false, Bool.or_true, if_true,
                 Bool.false_eq_true, if_false, List.length_cons] <;> omega

private theorem mono (U : List Nat) (p q : Nat → Bool) :
    count U q ≤ count U (fun x => p x || q x) := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    unfold count at *
    cases hp : p a <;> cases hq : q a <;>
      simp only [List.filter_cons, hp, hq, Bool.or_false, Bool.or_true, if_true,
                 Bool.false_eq_true, if_false, List.length_cons] <;> omega

private theorem gain (U : List Nat) (p q : Nat → Bool) (x : Nat)
    (hx : x ∈ U) (hp : p x = true) (hq : q x = false) :
    count U q < count U (fun y => p y || q y) := by
  induction hx with
  | @head t =>
    have h := mono t p q
    unfold count at *
    simp only [List.filter_cons, hp, hq, Bool.or_false, if_true, Bool.false_eq_true,
               if_false, List.length_cons]
    omega
  | @tail a t _ ih =>
    unfold count at *
    cases ha : p a <;> cases hb : q a <;>
      simp only [List.filter_cons, ha, hb, Bool.or_false, Bool.or_true, if_true,
                 Bool.false_eq_true, if_false, List.length_cons] <;> omega

private theorem missing {U : List Nat} {p : Nat → Bool}
    (h : ¬ ∀ x ∈ U, p x = true) : ∃ x ∈ U, p x ≠ true := by
  induction U with
  | nil => exact False.elim (h (fun _ hx => (List.not_mem_nil hx).elim))
  | cons a t ih =>
    by_cases ha : p a = true
    · have h' : ¬ ∀ x ∈ t, p x = true := by
        intro he
        apply h
        intro x hx
        rcases List.mem_cons.mp hx with eq | mem
        · exact eq.symm ▸ ha
        · exact he x mem
      obtain ⟨x, hx, ne⟩ := ih h'
      exact ⟨x, List.mem_cons_of_mem _ hx, ne⟩
    · exact ⟨a, List.mem_cons_self .., ha⟩

private theorem step (U : List Nat) (s : Rows) {d : Nat} (hd : 0 < d) :
    ∃ r : Nat, r < d ∧ min U.length (value U s + 1) ≤ value U ((d,r) :: s) := by
  by_cases all : ∀ x ∈ U, covered s x = true
  · refine ⟨0, hd, ?_⟩
    have h := mono U (hit (d,0)) (covered s)
    have hc : value U s = U.length := congrArg List.length (List.filter_eq_self.mpr all)
    change value U s ≤ value U ((d,0) :: s) at h
    omega
  · obtain ⟨x, hx, miss⟩ := missing all
    refine ⟨x % d, Nat.mod_lt _ hd, ?_⟩
    have h := gain U (hit (d,x % d)) (covered s) x hx
      (by simp [hit]) (Bool.eq_false_iff.mpr miss)
    exact Nat.le_trans (Nat.min_le_right _ _) h


/-- Extend an arbitrary partial assignment with one residue for each unused slot. -/
private theorem fill (U F D : List Nat) (s : Rows)
    (pos : ∀ d ∈ F, 0 < d) (leg : Legal s) (perm : (s.map Prod.fst ++ D).Perm F) :
    ∃ t, Full F t ∧ min U.length (value U s + D.length) ≤ value U t := by
  induction D generalizing s with
  | nil =>
    rw [List.append_nil] at perm
    exact ⟨s, ⟨leg, perm⟩, Nat.min_le_right _ _⟩
  | cons d D ih =>
    have hd := pos d (perm.mem_iff.mp (List.mem_append.mpr (.inr (List.mem_cons_self ..))))
    obtain ⟨r, hr, improved⟩ := step U s hd
    have leg' : Legal ((d,r) :: s) := by
      intro c hc
      rcases List.mem_cons.mp hc with eq | mem
      · exact eq.symm ▸ hr
      · exact leg c mem
    have perm' : (((d,r) :: s).map Prod.fst ++ D).Perm F :=
      List.perm_middle.symm.trans perm
    obtain ⟨t, full, le⟩ := ih _ leg' perm'
    refine ⟨t, full, ?_⟩
    rw [List.length_cons]
    omega

private def extra (U : List Nat) (p : Nat → Bool) (s : Rows) : Nat :=
  count U (fun x => p x || covered s x)

private theorem add_row (U : List Nat) (p : Nat → Bool) (a : Nat × Nat) (s : Rows) :
    extra U p (a :: s) = extra U (fun x => p x || hit a x) s := by
  simp only [extra, covered, List.any_cons, Bool.or_assoc]

private theorem small_row (U : List Nat) (p : Nat → Bool) (a : Nat × Nat) (s : Rows) :
    extra U p (a :: s) ≤ count U (hit a) + extra U p s := by
  have eq : extra U p (a :: s) =
      count U (fun x => hit a x || (p x || covered s x)) := by
    simp only [extra, covered, List.any_cons, Bool.or_left_comm]
  rw [eq]
  exact or_bound _ _ _

/-- Drop low-incidence rows, with any previously selected rows already
represented by p. This accounts for all overlaps. -/
private theorem prune (U : List Nat) (s : Rows) (leg : Legal s) (p : Nat → Bool) :
    ∃ t : Rows, ∃ D : List Nat, Legal t ∧ (∀ a ∈ t, 2 ≤ count U (hit a)) ∧
      (t.map Prod.fst ++ D).Perm (s.map Prod.fst) ∧
      extra U p s ≤ extra U p t + D.length := by
  induction s generalizing p with
  | nil => exact ⟨[], [], leg, fun _ h => (List.not_mem_nil h).elim, .refl _, Nat.le_refl _⟩
  | cons a s ih =>
    have ls : Legal s := fun c h => leg c (List.mem_cons_of_mem _ h)
    by_cases many : 2 ≤ count U (hit a)
    · obtain ⟨t, D, lt, multi, perm, le⟩ := ih ls (fun x => p x || hit a x)
      refine ⟨a :: t, D, ?_, ?_, .cons a.1 perm, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with eq | mem
        · exact eq.symm ▸ leg a (List.mem_cons_self ..)
        · exact lt c mem
      · intro c hc
        rcases List.mem_cons.mp hc with eq | mem
        · exact eq.symm ▸ many
        · exact multi c mem
      · rw [add_row, add_row U p a t]
        exact le
    · obtain ⟨t, D, lt, multi, perm, le⟩ := ih ls p
      refine ⟨t, a.1 :: D, lt, multi, List.perm_middle.trans (.cons a.1 perm), ?_⟩
      have h := small_row U p a s
      rw [List.length_cons]
      omega

/-- Signed bonus. Repeated or overlapping supports may give negative scores. -/
def bonus (U : List Nat) (s : Rows) : Int := (value U s : Int) - (s.length : Int)

/-- Every threshold for the optimum is equivalent to a threshold for the
multi-hit problem, including the boundary cases U = [] and F = []. -/
theorem threshold (U F : List Nat) (pos : ∀ d ∈ F, 0 < d) (k : Nat) :
    (∃ t, Full F t ∧ k ≤ value U t) ↔
    k ≤ U.length ∧ ∃ s, Selection U F s ∧ (k : Int) ≤ (F.length : Int) + bonus U s := by
  constructor
  · rintro ⟨t, ⟨leg, perm⟩, le⟩
    obtain ⟨s, D, legal, multi, split, bound⟩ := prune U t leg (fun _ => false)
    have groups := split.trans perm
    refine ⟨Nat.le_trans le (List.length_filter_le _ _), s, ⟨legal, multi, D, groups⟩, ?_⟩
    have length := groups.length_eq
    rw [List.length_append, List.length_map] at length
    change value U t ≤ value U s + D.length at bound
    unfold bonus
    omega
  · rintro ⟨cap, s, ⟨leg, _, D, perm⟩, le⟩
    obtain ⟨t, full, bound⟩ := fill U F D s pos leg perm
    have length := perm.length_eq
    rw [List.length_append, List.length_map] at length
    refine ⟨t, full, ?_⟩
    unfold bonus at le
    omega

def BestBonus (U F : List Nat) (b : Int) : Prop :=
  (∃ s, Selection U F s ∧ bonus U s = b) ∧ (∀ s, Selection U F s → bonus U s ≤ b)

def BestValue (U F : List Nat) (n : Nat) : Prop :=
  (∃ t, Full F t ∧ value U t = n) ∧ (∀ t, Full F t → value U t ≤ n)

private theorem empty_selection (U F : List Nat) : Selection U F [] :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    F, .refl _⟩

/-- Proposition 3. Given the maximum bonus b, the displayed capped sum is
attained by a full assignment and dominates every full assignment. -/
theorem completion (U F : List Nat) (pos : ∀ d ∈ F, 0 < d) {b : Int}
    (best : BestBonus U F b) : BestValue U F (min U.length (F.length + b.toNat)) := by
  have nonneg := best.2 [] (empty_selection U F)
  unfold bonus at nonneg
  rw [List.length_nil] at nonneg
  have upper : ∀ t, Full F t → value U t ≤ min U.length (F.length + b.toNat) := by
    intro t full
    obtain ⟨cap, s, sel, le⟩ := (threshold U F pos (value U t)).mp ⟨t, full, Nat.le_refl _⟩
    have h := best.2 s sel
    omega
  obtain ⟨s, sel, eq⟩ := best.1
  obtain ⟨t, full, le⟩ := (threshold U F pos (min U.length (F.length + b.toNat))).mpr
    ⟨Nat.min_le_left _ _, s, sel, by omega⟩
  exact ⟨⟨t, full, Nat.le_antisymm (upper t full) le⟩, upper⟩

/-- A nonempty predicate on natural numbers with a known upper bound
attains its largest element. The case split uses ordinary excluded middle. -/
private theorem bounded_max (P : Nat → Prop) (n : Nat) (zero : P 0)
    (bound : ∀ i, P i → i ≤ n) : ∃ k, P k ∧ ∀ i, P i → i ≤ k := by
  induction n with
  | zero => exact ⟨0, zero, bound⟩
  | succ n ih =>
    rcases Classical.em (P (n + 1)) with yes | no
    · exact ⟨n + 1, yes, bound⟩
    · refine ih (fun i pi => ?_)
      have le := bound i pi
      have ne : i ≠ n + 1 := fun eq => no (eq ▸ pi)
      omega

/-- An optimal selection exists. The empty selection has bonus zero, and
the number of residual points bounds positive bonuses. -/
theorem exists_best_bonus (U F : List Nat) : ∃ b, BestBonus U F b := by
  let P := fun i : Nat => ∃ s, Selection U F s ∧ bonus U s = (i : Int)
  have zero : P 0 := by
    refine ⟨[], empty_selection U F, ?_⟩
    have h : U.filter (covered []) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x _
      simp [covered]
    simp [bonus, value, count, h]
  have bound : ∀ i, P i → i ≤ U.length := by
    rintro i ⟨s, _, eq⟩
    have le : value U s ≤ U.length := List.length_filter_le _ _
    unfold bonus at eq
    omega
  obtain ⟨k, hk, upper⟩ := bounded_max P U.length zero bound
  refine ⟨(k : Int), hk, ?_⟩
  intro s sel
  by_cases h : 0 ≤ bonus U s
  · have le := upper (bonus U s).toNat ⟨s, sel, (Int.toNat_of_nonneg h).symm⟩
    omega
  · omega

/-- Unconditional attained-maximum form of the tail-completion identity. -/
theorem exact_maxima (U F : List Nat) (pos : ∀ d ∈ F, 0 < d) :
    ∃ b, BestBonus U F b ∧ BestValue U F (min U.length (F.length + b.toNat)) := by
  obtain ⟨b, best⟩ := exists_best_bonus U F
  exact ⟨b, best, completion U F pos best⟩

end Zhang.Tail

/- Audit.lean -/
/-! Inspect the definitions, resulting proof and transitive axiom dependencies. -/

namespace Zhang
/-- Two distinct normalized covering systems realizing the smaller LCM. -/
theorem smaller_lcm :
    (∃ A B : List (Nat × Int), Explicit A ∧ Explicit B ∧ A ≠ B) ∧
    1663200 < (3326400 : Nat) :=
  ⟨⟨witnessA, witnessB, explicitA, explicitB, witnesses_differ⟩, by decide⟩
end Zhang

#print axioms Zhang.smaller_lcm
