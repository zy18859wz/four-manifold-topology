import EmbeddedSurfaces.Geometry.SeedSeamLongitudes
import Mathlib.Analysis.Convex.PathConnected

/-! Straight page arcs through a single paired port, with two distinct
endpoints along the south edge. The two legs meet in the quotient at
the common port midpoint. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace EmbeddedSurfaces.Geometry.Seed.FirstChords
open ProductMarking HeightBall PolygonTransport PageBoundary PageGaps
attribute [local irreducible] ProductMarking.actual Seed.level Seed.surface
variable {g : ℕ}
def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
def southAt (a : unitInterval) : Square := ⟨(a.val,-1),by
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]; simp [abs_of_nonneg a.2.1,a.2.2]⟩
def segment (a b : Square) : Path a b where
  toFun t := ⟨Path.segment a.val b.val t, (convex_closedBall (0:Plane) (1:ℝ)).segment_subset a.property b.property
    (Path.range_segment a.val b.val ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment a.val b.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a.val b.val).source
  target' := Subtype.ext (Path.segment a.val b.val).target
def leg (a : unitInterval) (i : Fin g) (b : Bool) : Path (quotient g (southAt a)) (quotient g (port i b half)) :=
  ((segment (southAt a) (port i b half)).map (quotient g).continuous)

def arc (a b : unitInterval) (i : Fin g) (v : Bool) : Path (quotient g (southAt a)) (quotient g (southAt b)) :=
  (leg a i v).trans (((leg b i (!v)).cast rfl (identified i v half)).symm)

/-- The class of the straight two-leg arc between the two southern
whiskers is the signed, paired-port generator in the based page group. -/
theorem read_arc (a b : unitInterval) (i : Fin g) (v : Bool) :
    toLoop (whisker g (southAt a) ▷ .mk (arc a b i v) ▷ (whisker g (southAt b)).symm) =
      generatorAt i v half := by
  have h (x : unitInterval) (t : Bool) :
      whisker g (southAt x) ▷ .mk (leg x i t)=whisker g (port i t half) :=
    traverse g (.mk (segment (southAt x) (port i t half)))
  have cancel {X : Type} [TopologicalSpace X] {x y z p l : X} (w : Arrow x y) (j : Arrow x z)
      (f : Path y p) (q : Path z l) (e : p=l) :
      toLoop (w ▷ .mk (f.trans (q.cast rfl e).symm) ▷ j.symm)=jump (w ▷ .mk f) (j ▷ .mk q) e := by
    subst l
    simp [jump,Path.Homotopic.Quotient.trans_assoc]
  change toLoop (_ ▷ .mk ((leg a i v).trans (((leg b i (!v)).cast rfl _).symm)) ▷ _) = _
  rw [cancel,h,h]; rfl

private theorem pair_eq {x y : Square} (e : quotient g x=quotient g y) :
    x=y ∨ x.val.2=1 ∧ y.val.2=1 := by
  rcases Quotient.exact e with h|⟨i,b,t,rfl,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl,rfl⟩
private theorem leg_values (a : unitInterval) (i : Fin g) (b : Bool) (t : unitInterval) :
    (segment (southAt a) (port i b half) t).val =
      ((1-t.val)*a.val + t.val*(port i b half).val.1,2*t.val-1) := by
  change AffineMap.lineMap (southAt a).val (port i b half).val t.val=_
  rw [AffineMap.lineMap_apply_module]
  apply Prod.ext
  · change (1-t.val)*a.val+t.val*(port i b half).val.1=_; rfl
  · change (1-t.val)*(-1)+t.val*1=_; ring

theorem leg_injective (a : unitInterval) (i : Fin g) (b : Bool) : Injective (leg a i b) := by
  intro t u h
  rcases pair_eq h with e|⟨e,f⟩
  · have eqn := congrArg (fun z : Square => z.val.2) e
    change (segment _ _ t).val.2=(segment _ _ u).val.2 at eqn
    rw [leg_values,leg_values] at eqn
    apply Subtype.ext; dsimp only at eqn; linarith
  · change (segment _ _ t).val.2=1 at e
    change (segment _ _ u).val.2=1 at f
    rw [leg_values] at e f
    apply Subtype.ext; dsimp only at e f; linarith

theorem legs_meet_only_at_port {a b : unitInterval} (hab : a<b) (i : Fin g)
    (ports : (port i false half).val.1 ≤ (port i true half).val.1) {t u : unitInterval}
    (eqn : leg a i false t=leg b i true u) : t=1 ∧ u=1 := by
  rcases pair_eq eqn with h|⟨h,j⟩
  · have he := congrArg Subtype.val h
    change (segment _ _ t).val=(segment _ _ u).val at he
    rw [leg_values,leg_values] at he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp only at hx hy
    have tu : t=u := Subtype.ext (by linarith)
    subst u
    have tt : t=1 := by
      apply Subtype.ext; change t.val=1
      by_contra ne
      have strict := mul_lt_mul_of_pos_left (show a.val<b.val from hab) (sub_pos.mpr (lt_of_le_of_ne t.2.2 ne))
      have weak := mul_le_mul_of_nonneg_left ports t.2.1
      linarith
    exact ⟨tt,tt⟩
  · change (segment _ _ t).val.2=1 at h
    change (segment _ _ u).val.2=1 at j
    rw [leg_values] at h j
    dsimp only at h j
    exact ⟨Subtype.ext (show t.val=1 by linarith),Subtype.ext (show u.val=1 by linarith)⟩

theorem port_order (i : Fin g) : (port i false half).val.1 < (port i true half).val.1 := by
  have slots : slot i false < slot i true := by unfold slot; simp only [Bool.false_eq_true,ite_false,ite_true]; split_ifs <;> omega
  have p : (position (slot i false) : ℝ)+10 ≤ position (slot i true) := by exact_mod_cast position_gap slots
  change ((position (slot i false):ℝ)-1+2*(1/2))/(16*radius g) <
    ((position (slot i true):ℝ)-1+2*(1-1/2))/(16*radius g)
  apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) (radius_pos g))
  linarith

private theorem join_injective {X : Type} [TopologicalSpace X] {a b z : X} (f : Path a z) (h : Path b z)
    (fi : Injective f) (hi : Injective h) (meet : ∀ t u,f t=h u → t=1 ∧ u=1) :
    Injective (f.trans h.symm) := by
  intro t u eqn
  simp only [Path.trans_apply] at eqn
  split_ifs at eqn with ht hu hu
  · have e := congrArg Subtype.val (fi eqn)
    exact Subtype.ext (by dsimp only at e; linarith)
  · obtain ⟨e,k⟩ := meet _ _ eqn
    have et := congrArg Subtype.val e
    have eu := congrArg Subtype.val k
    change 2*t.val=1 at et
    change 1-(2*u.val-1)=1 at eu
    exact Subtype.ext (by linarith)
  · obtain ⟨e,k⟩ := meet _ _ eqn.symm
    have et := congrArg Subtype.val k
    have eu := congrArg Subtype.val e
    change 2*u.val=1 at eu
    change 1-(2*t.val-1)=1 at et
    exact Subtype.ext (by linarith)
  · have e := congrArg Subtype.val (hi eqn)
    change 1-(2*t.val-1)=1-(2*u.val-1) at e
    exact Subtype.ext (by linarith)

/-- Both oriented page arcs of the even itinerary are actual topological
embeddings. They have opposite endpoint order on the south edge. -/
theorem embedded {a b : unitInterval} (hab : a<b) (i : Fin g) :
    IsEmbedding (arc a b i false) ∧ IsEmbedding (arc b a i true) := by
  let _ := PerimeterArcs.page_t2 g
  have meet := @legs_meet_only_at_port g a b hab i (port_order i).le
  constructor
  · refine ((arc a b i false).continuous.isClosedEmbedding ?_).isEmbedding
    exact join_injective _ _ (leg_injective a i false) (leg_injective b i true) (fun _ _ h => meet h)
  · refine ((arc b a i true).continuous.isClosedEmbedding ?_).isEmbedding
    exact join_injective _ _ (leg_injective b i true) (leg_injective a i false) (fun _ _ h => (meet h.symm).symm)


/-- The entire vertical fiber distinguishes the boundary from the page interior. -/
def onBoundary (g : ℕ) (q : Page g) := ∀ t : unitInterval, ((actual g).symm (q,t)).val∈surface g

theorem south_boundary (a : unitInterval) : onBoundary g (quotient g (southAt a)) := by
  refine edge_mem g (southAt a) ?_ ?_
  · change max |a.val| |(-1:ℝ)|=1
    simp [abs_of_nonneg a.2.1,max_eq_right a.2.2]
  · intro i b t h
    have j:=congrArg (fun w : Square => w.val.2) h
    exact (by norm_num : (-1:ℝ)≠1) j

theorem leg_boundary {a : unitInterval} (ha : a<1) (i : Fin g) (b : Bool) (t : unitInterval) :
    onBoundary g (leg a i b t) ↔ t=0 := by
  constructor
  · intro all
    by_contra ht
    let q:=segment (southAt a) (port i b half) t
    have edge := ((surface_iff g q half).mp (all half)).resolve_left (by
      rintro (zero|one) <;> apply_fun Subtype.val at * <;> norm_num [half] at *)
    by_cases full : t=1
    · subst t
      have hq : q=port i b half := (segment _ _).target
      rcases edge.2 i b half hq with z|z <;> have e := congrArg Subtype.val z <;> norm_num [half] at e
    · have pos : 0<t.val := lt_of_le_of_ne t.2.1 (fun h => ht (Subtype.ext h.symm))
      have less : t.val<1 := lt_of_le_of_ne t.2.2 (fun h => full (Subtype.ext h))
      have bound := (max_le_iff.mp (show max |(port i b half).val.1| |(port i b half).val.2|≤1 from
        mem_closedBall_zero_iff.mp (port i b half).property)).1
      have lim := abs_le.mp bound
      have ha' : a.val<1 := ha
      have low := mul_le_mul_of_nonneg_left lim.1 t.2.1
      have high := mul_le_mul_of_nonneg_left lim.2 t.2.1
      have upper := mul_lt_mul_of_pos_left ha' (sub_pos.mpr less)
      have lower := mul_lt_mul_of_pos_left (show (-1:ℝ)<a.val by linarith [a.2.1]) (sub_pos.mpr less)
      have inner : ‖q.val‖<1 := by
        change max |(segment _ _ t).val.1| |(segment _ _ t).val.2|<1
        rw [leg_values]
        exact max_lt (abs_lt.mpr ⟨by dsimp only; linarith,by dsimp only; linarith⟩)
          (abs_lt.mpr ⟨by dsimp only; linarith,by dsimp only; linarith⟩)
      exact inner.ne edge.1
  · rintro rfl
    rw [Path.source]; exact south_boundary _

theorem arc_boundary {a b : unitInterval} (ha : a<1) (hb : b<1) (i : Fin g) (v : Bool) (t : unitInterval) :
    onBoundary g (arc a b i v t) ↔ t=0 ∨ t=1 := by
  constructor
  · intro h
    unfold arc at h
    rw [Path.trans_apply] at h
    split_ifs at h with first
    · obtain ht := (leg_boundary ha i v _).mp h
      have n := congrArg Subtype.val ht
      change 2*t.val=0 at n
      exact Or.inl (Subtype.ext (show t.val=0 by linarith))
    · obtain ht := (leg_boundary hb i (!v) _).mp h
      have n := congrArg Subtype.val ht
      change 1-(2*t.val-1)=0 at n
      exact Or.inr (Subtype.ext (show t.val=1 by linarith))
  · rintro (rfl|rfl) <;> simp only [Path.source,Path.target] <;> exact south_boundary _

end EmbeddedSurfaces.Geometry.Seed.FirstChords
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstChords.read_arc
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstChords.legs_meet_only_at_port
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstChords.embedded
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstChords.arc_boundary
