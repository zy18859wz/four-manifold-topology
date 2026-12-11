import SurfaceConcordance.SumGeometry
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The incidence graph of a two-colour open cover. The degree-zero
Mayer–Vietoris equation produces a separating potential for every
edge. Thus we obtain a tree without assuming any acyclicity statement. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology SimpleGraph CategoryTheory
universe u

def Sum.ConstantOnPaths {X : Type*} [TopologicalSpace X] (U : Set X) (f : X → ℤ) : Prop :=
  ∀ T ⊆ U, IsPathConnected T → ∀ x ∈ T, ∀ y ∈ T, f x = f y

/-- Degree zero of the cohomological MV sequence, when H¹(X;ℤ) is
zero by the hypothesis on π₁. A degree-zero cocycle is a function on
points constant on paths. Values outside its indicated open set do
not enter the formula. -/
axiom External.mv_degree_zero {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (triv : Subsingleton (FundamentalGroup X x))
    (U V : Set X) (opU : IsOpen U) (opV : IsOpen V) (cov : U ∪ V = univ)
    (f : X → ℤ) (hf : Sum.ConstantOnPaths (U ∩ V) f) :
    ∃ a b : X → ℤ, Sum.ConstantOnPaths U a ∧ Sum.ConstantOnPaths V b ∧
      ∀ y ∈ U ∩ V, a y - b y = f y

namespace Sum
variable {W : Type u} [TopologicalSpace W] {w : W}

theorem universal_group_trivial (C : SubgroupCover w ⊥) :
    Subsingleton (FundamentalGroup C.Total C.point) := by
  have inj : Function.Injective (FundamentalGroup.mapOfEq C.projection C.over) := by
      rcases C with @⟨E,top,pc,p,cov,v,h,im⟩
      subst w
      intro a b eq
      apply End.ext
      apply cov.injective_path_homotopic_map v v
      have h : FundamentalGroup.mapOfEq p (rfl : p v = p v) = FundamentalGroup.map p v := by
        ext g
        rw [FundamentalGroup.mapOfEq_apply]
        exact Path.Homotopic.Quotient.cast_rfl_rfl _
      change FundamentalGroup.mapOfEq p rfl a = FundamentalGroup.mapOfEq p rfl b at eq
      rw [h] at eq
      exact congrArg End.asHom eq
  have van (a : FundamentalGroup C.Total C.point) : FundamentalGroup.mapOfEq C.projection C.over a = 1 :=
    by
      apply Subgroup.mem_bot.mp
      apply le_of_eq C.image_eq
      exact ⟨a,rfl⟩
  exact ⟨fun a b => inj ((van a).trans (van b).symm)⟩

variable {X : Type u} [TopologicalSpace X] {I J : Type u} (U : I → Set X) (V : J → Set X)

def nerve {L : Type u} (R : L → Set X) : SimpleGraph L where
  Adj a b := a ≠ b ∧ (R a ∩ R b).Nonempty
  symm := by constructor; rintro a b ⟨ne,x,hx,hy⟩; exact ⟨ne.symm,x,hy,hx⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem nerve_connected [ConnectedSpace X] {L : Type u} (R : L → Set X)
    (op : ∀ a, IsOpen (R a)) (ne : ∀ a, (R a).Nonempty)
    (cov : (⋃ i, R i) = univ) : (nerve R).Connected := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨r,_⟩ := mem_iUnion.mp (show x ∈ ⋃ i, R i by rw [cov]; trivial)
  apply ((nerve R).connected_iff_exists_forall_reachable).mpr
  refine ⟨r,?_⟩
  intro t
  by_contra nt
  let A := {v | (nerve R).Reachable r v}
  let D := ⋃ i ∈ A, R i
  let E := ⋃ i ∉ A, R i
  have both : univ ⊆ D ∪ E := by
    intro z _
    obtain ⟨a,ha⟩ := mem_iUnion.mp (show z ∈ ⋃ i, R i by rw [cov]; trivial)
    by_cases h : a ∈ A
    · exact Or.inl (mem_iUnion₂.mpr ⟨a,h,ha⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨a,h,ha⟩)
  obtain ⟨x,hx⟩ := ne r
  obtain ⟨y,hy⟩ := ne t
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ D E
    (isOpen_biUnion fun i _ => op i) (isOpen_iUnion fun i => isOpen_iUnion fun _ => op i) both
    ⟨x,trivial,mem_iUnion₂.mpr ⟨r,Reachable.rfl,hx⟩⟩
    ⟨y,trivial,mem_iUnion₂.mpr ⟨t,nt,hy⟩⟩
  obtain ⟨i,hi,zi⟩ := mem_iUnion₂.mp hz
  obtain ⟨j,hj,zj⟩ := mem_iUnion₂.mp hz'
  have edge : (nerve R).Adj i j := ⟨fun h => hj (h ▸ hi),z,zi,zj⟩
  exact hj (Reachable.trans hi edge.reachable)

def patches : I ⊕ J → Set X := _root_.Sum.elim U V

theorem patches_cover (cov : (⋃ i, U i) ∪ (⋃ j, V j) = univ) :
    (⋃ a, patches U V a) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ (⋃ i, U i) ∪ (⋃ j, V j) := by rw [cov]; trivial
  rcases hx with hl | hr
  · obtain ⟨i,h⟩ := mem_iUnion.mp hl
    exact mem_iUnion.mpr ⟨.inl i,h⟩
  · obtain ⟨j,h⟩ := mem_iUnion.mp hr
    exact mem_iUnion.mpr ⟨.inr j,h⟩

theorem same_member (op : ∀ i, IsOpen (U i)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    {T : Set X} (pc : IsPathConnected T) (h : T ⊆ ⋃ i, U i)
    {i : I} {x : X} (hx : x ∈ T) (hi : x ∈ U i) : T ⊆ U i := by
  let B := ⋃ j, ⋃ (_ : j ≠ i), U j
  have cut : Disjoint (U i) B := by
    apply Set.disjoint_left.mpr
    intro z zi zb
    obtain ⟨j,hj,zj⟩ := mem_iUnion₂.mp zb
    exact Set.disjoint_left.mp (dis hj) zj zi
  have both : T ⊆ U i ∪ B := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h hz)
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,e,hj⟩)
  exact (pc.isConnected.isPreconnected.subset_or_subset (op i)
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => op j) cut both).resolve_right
      (fun e => Set.disjoint_left.mp cut hi (e hx))

theorem bridge_of_potential {L : Type*} {G : SimpleGraph L} {r s : L}
    (F : L → ℤ) (ne : F r ≠ F s)
    (agree : ∀ a b, G.Adj a b → s(a,b) ≠ s(r,s) → F a = F b) :
    G.IsBridge s(r,s) := by
  apply isBridge_iff.mpr
  rintro ⟨p⟩
  apply ne
  clear ne
  have aux {u v} (q : (G.deleteEdges {s(r,s)}).Walk u v) : F u = F v := by
    induction q with
    | nil => rfl
    | cons adj _ ih =>
      obtain ⟨h,he⟩ := deleteEdges_adj.mp adj
      exact (agree _ _ h he).trans ih
  exact aux p

variable [PathConnectedSpace X] (x : X) (triv : Subsingleton (FundamentalGroup X x))
    (opU : ∀ i, IsOpen (U i)) (opV : ∀ j, IsOpen (V j))
    (disU : Pairwise fun i j => Disjoint (U i) (U j))
    (disV : Pairwise fun i j => Disjoint (V i) (V j))
    (pcU : ∀ i, IsPathConnected (U i)) (pcV : ∀ j, IsPathConnected (V j))
    (cov : (⋃ i, U i) ∪ (⋃ j, V j) = univ)

include x triv opU opV pcU pcV cov in
theorem patch_difference (f : X → ℤ) (hf : ConstantOnPaths ((⋃ i, U i) ∩ ⋃ j, V j) f) :
    ∃ F : I ⊕ J → ℤ, ∀ i j y, y ∈ U i ∩ V j → F (.inl i) - F (.inr j) = f y := by
  obtain ⟨a,b,ha,hb,h⟩ := External.mv_degree_zero x triv _ _
    (isOpen_iUnion opU) (isOpen_iUnion opV) cov f hf
  refine ⟨_root_.Sum.elim (fun i => a (pcU i).nonempty.some) (fun j => b (pcV j).nonempty.some),?_⟩
  intro i j y hy
  change a _ - b _ = _
  rw [ha (U i) (subset_iUnion U i) (pcU i) _ (pcU i).nonempty.some_mem y hy.1,
    hb (V j) (subset_iUnion V j) (pcV j) _ (pcV j).nonempty.some_mem y hy.2]
  exact h y ⟨subset_iUnion U i hy.1,subset_iUnion V j hy.2⟩

include opU opV disU disV in
theorem same_cross {T : Set X} (pc : IsPathConnected T) (h : T ⊆ (⋃ i, U i) ∩ ⋃ j, V j)
    {i : I} {j : J} {y : X} (hy : y ∈ T) (hi : y ∈ U i ∩ V j) : T ⊆ U i ∩ V j :=
  subset_inter (same_member U opU disU pc (h.trans inter_subset_left) hy hi.1)
    (same_member V opV disV pc (h.trans inter_subset_right) hy hi.2)

include x triv opU opV disU disV pcU pcV cov in
theorem cross_preconnected (i : I) (j : J) : IsPreconnected (U i ∩ V j) := by
  classical
  intro A B oa ob both ha hb
  by_contra no
  obtain ⟨r,hr,ra⟩ := ha
  obtain ⟨s,hs,sb⟩ := hb
  let f (z : X) : ℤ := if z ∈ (U i ∩ V j) ∩ A then 1 else 0
  have hf : ConstantOnPaths ((⋃ i, U i) ∩ ⋃ j, V j) f := by
    intro T ht pc a ha b hb
    have one (a b : X) (ha : a ∈ T) (hb : b ∈ T) (e : a ∈ (U i ∩ V j) ∩ A) :
        b ∈ (U i ∩ V j) ∩ A := by
      have sub := same_cross U V opU opV disU disV pc ht ha e.1
      refine ⟨sub hb,?_⟩
      rcases both (sub hb) with yes | bad
      · exact yes
      obtain ⟨z,hz,zz⟩ := pc.isConnected.isPreconnected _ _ oa ob (sub.trans both)
        ⟨a,ha,e.2⟩ ⟨b,hb,bad⟩
      exact False.elim (no ⟨z,sub hz,zz⟩)
    exact if_congr ⟨one a b ha hb, one b a hb ha⟩ rfl rfl
  obtain ⟨F,hF⟩ := patch_difference U V x triv opU opV pcU pcV cov f hf
  have eq := (hF i j r hr).symm.trans (hF i j s hs)
  have sa : s ∉ (U i ∩ V j) ∩ A := fun t => no ⟨s,hs,t.2,sb⟩
  have good : r ∈ (U i ∩ V j) ∩ A := ⟨hr,ra⟩
  simp only [f,if_pos good,if_neg sa] at eq
  exact one_ne_zero eq

include x triv opU opV disU disV pcU pcV cov in
theorem cross_bridge (i : I) (j : J) (ij : (U i ∩ V j).Nonempty) :
    (nerve (patches U V)).IsBridge s(.inl i,.inr j) := by
  classical
  let f (y : X) : ℤ := if y ∈ U i ∩ V j then 1 else 0
  have hf : ConstantOnPaths ((⋃ i, U i) ∩ ⋃ j, V j) f := by
    intro T ht pc a ha b hb
    exact if_congr ⟨fun h => same_cross U V opU opV disU disV pc ht ha h hb,
      fun h => same_cross U V opU opV disU disV pc ht hb h ha⟩ rfl rfl
  obtain ⟨F,hF⟩ := patch_difference U V x triv opU opV pcU pcV cov f hf
  have diff : F (.inl i) ≠ F (.inr j) := by
    obtain ⟨y,hy⟩ := ij
    have h := hF i j y hy
    simp only [f,if_pos hy] at h
    exact sub_ne_zero.mp (h ▸ (one_ne_zero : (1 : ℤ) ≠ 0))
  have zero (k : I) (l : J) (y : X) (hu : y ∈ U k) (hv : y ∈ V l)
      (ne : (s(.inl k,.inr l) : Sym2 (I ⊕ J)) ≠ s(.inl i,.inr j)) : F (.inl k) = F (.inr l) := by
    apply sub_eq_zero.mp
    rw [hF k l y ⟨hu,hv⟩]
    apply ite_eq_right
    intro h
    have ek : k = i := Classical.byContradiction fun e => Set.disjoint_left.mp (disU e) hu h.1
    have el : l = j := Classical.byContradiction fun e => Set.disjoint_left.mp (disV e) hv h.2
    exact ne (by rw [ek,el])
  apply bridge_of_potential F diff
  rintro (k|k) (l|l) ⟨neq,y,hu,hv⟩ ne
  · exact False.elim (Set.disjoint_left.mp (disU (fun e => neq (by rw [e]))) hu hv)
  · exact zero k l y hu hv ne
  · exact (zero l k y hv hu (fun e => ne (Sym2.eq_swap.trans e))).symm
  · exact False.elim (Set.disjoint_left.mp (disV (fun e => neq (by rw [e]))) hu hv)

include x triv opU opV disU disV pcU pcV cov in
theorem tree_two_colors : (nerve (patches U V)).IsTree := by
  constructor
  · exact nerve_connected _ (fun a => by cases a with
      | inl i => exact opU i
      | inr j => exact opV j) (fun a => by cases a with
      | inl i => exact (pcU i).nonempty
      | inr j => exact (pcV j).nonempty) (patches_cover U V cov)
  · apply isAcyclic_iff_forall_adj_isBridge.mpr
    rintro (k|k) (l|l) ⟨neq,y,hu,hv⟩
    · exact False.elim (Set.disjoint_left.mp (disU (fun e => neq (by rw [e]))) hu hv)
    · exact cross_bridge U V x triv opU opV disU disV pcU pcV cov k l ⟨y,hu,hv⟩
    · rw [Sym2.eq_swap]
      exact cross_bridge U V x triv opU opV disU disV pcU pcV cov l k ⟨y,hv,hu⟩
    · exact False.elim (Set.disjoint_left.mp (disV (fun e => neq (by rw [e]))) hu hv)

end Sum
end SurfaceConcordance
