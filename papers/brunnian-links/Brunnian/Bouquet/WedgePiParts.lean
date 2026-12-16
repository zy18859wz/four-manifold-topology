module

public import Brunnian.Bouquet.GraphWedge
public import Brunnian.Bouquet.Cluster
public import Brunnian.Bouquet.WedgePiAxes
public import Brunnian.Geometry.SphereTopology

/-!
# The summands of the sphere and circle bouquet

A point other than the common point has exactly one active coordinate.
The entire summand is the range of the corresponding insertion, and
projection to that coordinate gives its inverse there.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.WedgePi
open Set Function Appendix

abbrev Space (n m : ℕ) := Wedge (clusterBase n m) (Fin m)
abbrev Index (m : ℕ) := Fin (m-1) ⊕ Fin m

def base (n m : ℕ) : Space n m := Wedge.base (clusterBase n m) (Fin m) (clusterBase n m)

variable {n m : ℕ}

def sp (i : Fin (m-1)) : C(Space n m,S (n+1)) :=
  ⟨fun z => z.val.1.val i,(continuous_apply i).comp continuous_subtype_val.fst.subtype_val⟩

def cp (i : Fin m) : C(Space n m,Circle) :=
  ⟨fun z => z.val.2 i,(continuous_apply i).comp continuous_subtype_val.snd⟩

def active (z : Space n m) : Index m → Prop
  | .inl i => sp i z ≠ pole (n+1)
  | .inr i => cp i z ≠ 1

theorem inactive (i : Index m) : ¬ active (base n m) i := by
  cases i <;> exact fun h => h rfl

theorem base_of_inactive {z : Space n m} (h : ∀ i, ¬ active z i) : z = base n m := by
  refine Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => ?_))
  · exact not_ne_iff.mp (h (.inl i))
  · exact not_ne_iff.mp (h (.inr i))

theorem unique_active {z : Space n m} {i j : Index m} (u : active z i) (v : active z j) :
    i = j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (z.val.1.property i j u v)
    | inr j =>
      rcases z.property with h|⟨h,_⟩
      · exact (v (congrFun h j)).elim
      exact (u (congrArg (fun y : Cluster n m => y.val i) h)).elim
  | inr i =>
    rcases z.property with h|⟨h,k,a⟩
    · exact (u (congrFun h i)).elim
    cases j with
    | inl j => exact (v (congrArg (fun y : Cluster n m => y.val j) h)).elim
    | inr j =>
      have e : i = k := by_contra fun n => u (a i n)
      have f : j = k := by_contra fun n => v (a j n)
      rw [e,f]

def part (n : ℕ) (i : Index m) : Set (Space n m) := {z | z = base n m ∨ active z i}

theorem part_iff {z : Space n m} {i : Index m} :
    z ∈ part n i ↔ ∀ j, active z j → j = i := by
  constructor
  · rintro (rfl|u) j v
    · exact (inactive _ v).elim
    exact unique_active v u
  · intro h
    by_cases u : active z i
    · exact Or.inr u
    exact Or.inl (base_of_inactive fun j v => u ((h j v) ▸ v))

theorem open_sector (i : Index m) : IsOpen (part n i \ {base n m}) := by
  have e : part n i \ {base n m} = {z : Space n m | active z i} := by
    ext z
    exact ⟨fun a => a.1.resolve_left a.2,fun u => ⟨Or.inr u,fun h =>
      inactive i ((mem_singleton_iff.mp h) ▸ u)⟩⟩
  rw [e]
  cases i with
  | inl i => exact isOpen_ne_fun (sp i).continuous continuous_const
  | inr i => exact isOpen_ne_fun (cp i).continuous continuous_const

def sphereIn (i : Fin (m-1)) : C(S (n+1),Space n m) := by
  let f (s : S (n+1)) (j : Fin (m-1)) := if j = i then s else pole (n+1)
  have a (s) (j) (h : f s j ≠ pole (n+1)) : j = i :=
    by_contra fun e => h (ite_eq_right e)
  have c : Continuous f := by
    apply continuous_pi
    intro j
    unfold f
    split_ifs <;> fun_prop
  let g : C(S (n+1),Cluster n m) :=
    ⟨fun s => ⟨f s,fun j k h e => (a s j h).trans (a s k e).symm⟩,c.subtype_mk _⟩
  exact (Wedge.base (clusterBase n m) (Fin m)).comp g

def circleIn (i : Fin m) : C(Circle,Space n m) := Wedge.loop (clusterBase n m) i

theorem sp_in (i j : Fin (m-1)) (s : S (n+1)) :
    sp j (sphereIn i s) = if j = i then s else pole (n+1) := rfl

theorem cp_in (i j : Fin m) (c : Circle) :
    cp j (circleIn i c : Space n m) = if j = i then c else 1 := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    exact Wedge.loop_self (clusterBase n m) i c
  rw [ite_eq_right h]
  exact Wedge.loop_other (clusterBase n m) h c

theorem sphere_hit {z : Space n m} {i : Fin (m-1)} (u : z ∈ part n (.inl i)) :
    sphereIn i (sp i z) = z := by
  have a := part_iff.mp u
  refine Subtype.ext (Prod.ext (Subtype.ext (funext fun j => ?_)) (funext fun j => ?_))
  · change sp j (sphereIn i (sp i z)) = sp j z
    rw [sp_in]
    split
    · next h => rw [h]
    · next h => exact Eq.symm (by_contra fun e => h (Sum.inl.inj (a (.inl j) e)))
  · exact Eq.symm (by_contra fun e => Sum.inr_ne_inl (a (.inr j) e))

theorem circle_hit {z : Space n m} {i : Fin m} (u : z ∈ part n (.inr i)) :
    circleIn i (cp i z) = z := by
  have a := part_iff.mp u
  refine Subtype.ext (Prod.ext (Subtype.ext (funext fun j => ?_)) (funext fun j => ?_))
  · exact Eq.symm (by_contra fun e => Sum.inl_ne_inr (a (.inl j) e))
  · change cp j (circleIn i (cp i z) : Space n m) = cp j z
    rw [cp_in]
    split
    · next h => rw [h]
    · next h => exact Eq.symm (by_contra fun e => h (Sum.inr.inj (a (.inr j) e)))

theorem sphere_range (i : Fin (m-1)) : part n (.inl i) = range (sphereIn i) := by
  ext z
  constructor
  · exact fun h => ⟨_,sphere_hit h⟩
  · rintro ⟨s,rfl⟩
    apply part_iff.mpr
    rintro (j|j) u
    · exact congrArg Sum.inl (by_contra fun a => u ((sp_in i j s).trans (ite_eq_right a)))
    exact (u rfl).elim

theorem circle_range (i : Fin m) : part n (.inr i) = range (circleIn i) := by
  ext z
  constructor
  · exact fun h => ⟨_,circle_hit h⟩
  · rintro ⟨s,rfl⟩
    apply part_iff.mpr
    rintro (j|j) u
    · exact (u rfl).elim
    exact congrArg Sum.inr (by_contra fun a => u ((cp_in (n := n) i j s).trans (ite_eq_right a)))

theorem higher_simple (hn : 1 ≤ n) : SimplyConnectedSpace (S (n+1)) :=
  SphereTopology.metric_sphere_simply_connected (by rw [finrank_euclideanSpace_fin];omega)

def axes (hn : 1 ≤ n) (m : ℕ) : Axes (base n m) (Index m) where
  part := part n
  base _ := Or.inl rfl
  conn := by
    let _ := higher_simple hn
    intro i
    cases i with
    | inl i =>
      rw [sphere_range,← image_univ]
      exact isPathConnected_univ.image (sphereIn (n := n) i).continuous
    | inr i =>
      rw [circle_range,← image_univ]
      exact isPathConnected_univ.image (circleIn (n := n) i).continuous
  sector := open_sector
  unique x h := by
    obtain ⟨i,a⟩ := not_forall_not.mp (mt (@base_of_inactive n m x) h)
    exact ⟨i,Or.inr a,fun j u => part_iff.mp u i a |>.symm⟩

end Brunnian.Bouquet.WedgePi
