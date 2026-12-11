import SurfaceConcordance.EightDiskOutput

/-! A two-sided annulus on the orientation surface gives the entire
patch in the bundle. Both sides of the real fiber diameter, including
its core, are identified in the original bundle coordinates. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle.Double
open Band Band.Family Geometric Set Topology Manifold Filter CategoryTheory
open GraphBuild.Cyclic (toAnn toAnn_val)
open scoped Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E B X : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    {π : C(E,B)} (D : Double π) (i : C(X,D.Total))

theorem diameter_at {z : Cylinder} (hz : z ∈ strip) :
    (diameter level (toAnn z).1).val = slot z.2 0 := by
  apply Complex.ext
  · simp only [diameter,level,Complex.ofReal_re,toAnn_val hz,slot_re]
    ring
  · simp [diameter,slot_im]

theorem undo (u : Scale) (one : u 1 = 1) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    u (u.back x) = x := by
  have hu : u (-1) = -1 := (u.odd _).trans (congrArg Neg.neg one)
  obtain ⟨a,_,eq⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
    u.smooth.continuous.continuousOn (show x ∈ Icc (u (-1)) (u 1) by rwa [hu,one])
  rw [← eq,u.inv]

variable [ChartedSpace (Euc 2) E] [IsManifold (𝓡 2) ∞ E]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [T2Space E] [T2Space X] [SecondCountableTopology E] [SecondCountableTopology X]
    [CompactSpace E] [PathConnectedSpace E]

theorem ready_of_tube (hi : IsEmbedding i)
    (σ : C(B,X)) (contract : (ContinuousMap.id X).Homotopy (σ.comp (D.projection.comp i)))
    (sec : (D.projection.comp i).comp σ = ContinuousMap.id B)
    (l : E × ℂ → X) (lifted : ∀ a : E × Disk, ‖a.2.val‖ < 1 → i (l (placeDisk a)) = D.q a)
    (loc : ∀ z, ‖z.2‖ < 1 → IsLocalDiffeomorphAt prodModel (𝓡 4) ∞ l z)
    (j : C(Cylinder,E)) (inj : Function.Injective j)
    (equiv : ∀ z,j (twist z) = D.deck (j z))
    (et : Patch.Etale (n:=2) (j ∘ angular)) : D.Ready i := by
  have ef := D.seated_embedding i hi.injective l lifted loc
  let f : C(E,X) := ⟨l ∘ seat,ef.contMDiff.continuous⟩
  have F : i.comp f = D.lift level := by
    ext x
    change i (l (seat x)) = _
    rw [seat_eq]
    exact lifted _ (by simpa [pos,abs_of_pos level_pos] using level_lt)
  have h : (D.projection.comp i).comp f = π := by
    change D.projection.comp (i.comp f) = _
    rw [F,D.lift_over]
  refine ⟨f,ef,F,h,D.embedded_index _ σ contract sec f h,?_⟩
  obtain ⟨u,one,hu⟩ := axial_exists
  obtain ⟨P,sm,eq⟩ := from_overlap (f:=f) ef (room l j u)
    (smooth_room l j u hu loc et) (D.room_pairs i hi.injective l lifted j inj equiv u hu)
    (D.room_hit i hi.injective l lifted j u one hu)
  let c : C(UnitAddCircle,E) := ⟨fun a => j (a,0),j.continuous.comp (by fun_prop)⟩
  have odd (a) : c (a + half) = D.deck (c a) := by
    simpa [c,twist] using equiv (a,0)
  have cmp (z) (hz : z ∈ strip) : i (readout P (reference u z,0)) = D.bandRead c odd level z := by
    change i (P.P (z.1,0,u.back z.2,0)) = D.q (j (z.1,0),diameter level (toAnn z).1)
    rw [eq]
    change i (l (j (z.1,narrow 0),slot (u (u.back z.2)) (narrow 0))) = _
    rw [narrow.zero,undo u one z.2 hz.2,← diameter_at hz]
    apply lifted (j (z.1,0),diameter level (toAnn z).1)
    change ‖(diameter level (toAnn z).1).val‖ < 1
    rw [diameter_at hz]
    exact slot_lt ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩ (by norm_num)
  obtain ⟨t,core,out⟩ := D.inside_core i hi f F c odd (readout P) (reference u) cmp
  let A := (l ∘ body j) '' box
  have sub : range P.P ⊆ A := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,compress_in u hu z,(congrFun eq z).symm⟩
  have kc : IsCompact A := box_compact.image_of_continuousOn (fun z hz =>
    ((loc _ (body_lt j z hz)).contMDiffAt.continuousAt.comp (body_cont j).continuousAt).continuousWithinAt)
  have rim : f (c 0) ∈ A := by
    have h0 := cmp (0,1) ⟨mem_univ _,by norm_num,le_rfl⟩
    rw [D.read_rim] at h0
    have z : f (c 0) = readout P (reference u (0,1),0) :=
      hi.injective ((DFunLike.congr_fun F (c 0)).trans h0.symm)
    rw [z]
    exact sub ⟨(0,0,u.back 1,0),rfl⟩
  have miss : f (j (0,2)) ∉ A := D.reserve i hi.injective l lifted j inj equiv
  refine ⟨P,A,j (0,2),c 0,u,t,kc,sub,miss,rim,fun e => miss (e.symm ▸ rim),
     ⟨sm,fun z => sub (mem_range_self z),(adapt_readout sm u one).radial⟩,core,out,c,odd,?_,rfl,cmp⟩
  exact fun a b hab => congrArg Prod.fst (inj hab)

end SurfaceConcordance.DiskBundle.Double
