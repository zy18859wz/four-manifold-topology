import EmbeddedSurfaces.Geometry.SeedPageCircuit
import EmbeddedSurfaces.Geometry.SeedPageWall
/-! A finite disjoint union of compact intervals maps onto the entire
physical vertical perimeter, including the paired bank endpoints. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.PerimeterArcs
open HeightBall ProductMarking PagePerimeter PageGaps
variable {g : ℕ}

def sideEquiv (g : ℕ) : Side g ≃ₜ PageBoundary.perimeter g where
  toFun q := ⟨q.val,by
    let t : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
    have e := (PageBoundary.wall_iff (q.val,t)).mpr (q.property t)
    rcases e with (h|h)|h
    · have H := congrArg Subtype.val h; change (1:ℝ)/2=0 at H; norm_num at H
    · have H := congrArg Subtype.val h; change (1:ℝ)/2=1 at H; norm_num at H
    · exact h⟩
  invFun q := ⟨q.val,fun t => (PageBoundary.wall_iff (q.val,t)).mp (Or.inr q.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def lo (g n : ℕ) : ℝ := if n=0 then -3 else right g (n-1)
def hi (g n : ℕ) : ℝ := if n=2*g then 5 else left g n

theorem intervalEdge (g : ℕ) (hg : 0<g) (n : Fin (2*g+1)) : Edge g (lo g n) (hi g n) := by
  rcases n with ⟨k,hk⟩
  by_cases h₀ : k=0
  · subst k; simpa [lo,hi,show 0≠2*g by omega] using initial g hg
  by_cases h₁ : k=2*g
  · simpa [lo,hi,h₀,h₁,hg.ne'] using terminal g (k-1) (by omega)
  · simpa [lo,hi,h₀,h₁,Nat.sub_add_cancel (show 1≤k by omega)] using
      (gapEdge (g:=g) (k:=k-1) (by omega))

def arc (g : ℕ) (hg : 0<g) (n : Fin (2*g+1)) : C(unitInterval,PageBoundary.perimeter g) :=
  (sideEquiv g : C(_, _)).comp (intervalEdge g hg n).path.toContinuousMap

def cover (g : ℕ) (hg : 0<g) : C(Fin (2*g+1) × unitInterval,PageBoundary.perimeter g) :=
  ⟨fun z => arc g hg z.1 z.2, continuous_prod_of_discrete_left.mpr fun i => (arc g hg i).continuous⟩

theorem inside_port (i : Fin g) (b : Bool) (a : ℝ)
    (H : a ∈ Ioo (left g (slot i b)) (right g (slot i b))) :
    ∃ u : unitInterval, 0<u.val ∧ u.val<1 ∧ rim a=port i b u := by
  let j:=slot i b
  have d : 0<16*radius g := mul_pos (by norm_num) (radius_pos g)
  have A : (position j:ℝ)-1 < (a-1)*(16*radius g) :=
    (div_lt_iff₀ d).mp (show ((position j:ℝ)-1)/(16*radius g)<a-1 by
      have h : 1+((position j:ℝ)-1)/(16*radius g)<a := H.1; linarith)
  have B : (a-1)*(16*radius g) < (position j:ℝ)+1 :=
    (lt_div_iff₀ d).mp (show a-1<((position j:ℝ)+1)/(16*radius g) by
      have h : a<1+((position j:ℝ)+1)/(16*radius g) := H.2; linarith)
  let v := ((a-1)*(16*radius g) - (position j:ℝ)+1)/2
  have v₀ : 0<v := by unfold v; linarith
  have v₁ : v<1 := by unfold v; linarith
  have bounds := mark_bounds (slot_lt i b)
  have formula := rim_top (show a∈Icc (0:ℝ) 2 from ⟨(bounds.1.trans H.1).le,(H.2.trans bounds.2.2).le⟩)
  cases b
  · refine ⟨⟨v,v₀.le,v₁.le⟩,v₀,v₁,Subtype.ext ?_⟩
    rw [formula]; refine Prod.ext ?_ rfl
    change a-1 = ((position j:ℝ)-1+2*v)/(16*radius g)
    apply (eq_div_iff d.ne').mpr; dsimp [v]; ring
  · refine ⟨⟨1-v,by linarith,by linarith⟩,by change 0<1-v; linarith,by change 1-v<1; linarith,Subtype.ext ?_⟩
    rw [formula]; refine Prod.ext ?_ rfl
    change a-1 = ((position j:ℝ)-1+2*(1-(1-v)))/(16*radius g)
    apply (eq_div_iff d.ne').mpr; dsimp [v]; ring

theorem cover_surjective (g : ℕ) (hg : 0<g) : Surjective (cover g hg) := by
  classical
  rintro ⟨y,q,rfl,hq,ports⟩
  obtain ⟨a,ha,reflq⟩ := rim_surjective q hq
  subst q
  have noport (k : ℕ) (hk : k<2*g) : ¬a ∈ Ioo (left g k) (right g k) := by
    obtain ⟨i,b,rfl⟩ := PageOrder.slot_onto hk
    intro H
    obtain ⟨u,hu,hu',eqn⟩ := inside_port i b a H
    rcases ports i b u eqn with rfl|rfl
    · exact lt_irrefl _ hu
    · exact lt_irrefl _ hu'
  have ex : ∃ n : ℕ, n≤2*g ∧ a≤hi g n := ⟨2*g,le_rfl,by simpa [hi] using ha.2⟩
  let k := Nat.find ex
  have K : k≤2*g ∧ a≤hi g k := Nat.find_spec ex
  have start : lo g k≤a := by
    by_cases h₀ : k=0
    · simpa [lo,h₀] using ha.1
    · have h₁ : k-1<k := by omega
      have small : k-1<2*g := by omega
      have before : ¬(k-1≤2*g ∧ a≤hi g (k-1)) := Nat.find_min ex h₁
      have l : left g (k-1)<a := lt_of_not_ge (fun ak => before ⟨small.le,by simpa [hi,small.ne] using ak⟩)
      simpa [lo,h₀] using (le_of_not_gt (fun h => noport _ small ⟨l,h⟩))
  let idx : Fin (2*g+1) := ⟨k,by omega⟩
  let E := intervalEdge g hg idx
  have D : 0 < hi g k - lo g k := sub_pos.mpr E.strict
  let u : unitInterval := ⟨(a-lo g k)/(hi g k-lo g k),div_nonneg (sub_nonneg.mpr start) D.le,
    (div_le_one D).mpr (by linarith [K.2])⟩
  refine ⟨(idx,u),Subtype.ext ?_⟩
  change Quotient.mk _ (rim (Edge.slide (lo g k) (hi g k) u)) = Quotient.mk _ (rim a)
  congr 2
  change lo g k + (a-lo g k)/(hi g k-lo g k)*(hi g k-lo g k)=a
  rw [div_mul_cancel₀ _ D.ne']; ring

theorem page_t2 (g : ℕ) : T2Space (Page g) := by
  letI : T2Space (Page g × unitInterval) := (actual g).t2Space
  exact (isEmbedding_prodMkLeft (X:=Page g) (0:unitInterval)).t2Space

theorem locally_path_connected (g : ℕ) (hg : 0<g) : LocallyPathConnectedSpace (PageBoundary.perimeter g) := by
  letI := page_t2 g
  have Q : IsQuotientMap (cover g hg) := (cover g hg).continuous.isClosedMap.isQuotientMap
    (cover g hg).continuous (cover_surjective g hg)
  letI : LocallyPathConnectedSpace unitInterval := (isQuotientMap_projIcc (a:=(0:ℝ)) (b:=1) (h:=by norm_num)).locallyPathConnectedSpace
  exact Q.locallyPathConnectedSpace

end EmbeddedSurfaces.Geometry.Seed.PerimeterArcs
#print axioms EmbeddedSurfaces.Geometry.Seed.PerimeterArcs.cover_surjective
#print axioms EmbeddedSurfaces.Geometry.Seed.PerimeterArcs.locally_path_connected
