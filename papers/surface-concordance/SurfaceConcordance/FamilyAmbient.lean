import SurfaceConcordance.CoherentFamily
import SurfaceConcordance.FamilyBasing
import SurfaceConcordance.Theorem61

/-! Identify the common coordinates of the family with the marked
ambient value at its actual initial member. All covers keep the given
total space, projection, and distinguished point. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount SmoothInterior CategoryTheory
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S X W : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace W]
  {w : W}
section
variable {H K : Subgroup (FundamentalGroup W w)}

/-- Retain the original pointed cover and change only the proof of the
identified image subgroup. -/
def remarked (C : SubgroupCover w H) (e : H = K) : SubgroupCover w K :=
  { C with image_eq := C.image_eq.trans e }

def transportVector (e : H = K) (q : ObstructionVector H) : ObstructionVector K := e ▸ q

theorem transportVector_eq (C : SubgroupCover w H) (e : H = K)
    (q : ObstructionVector (pointedSubgroup C.projection C.point)) :
    transportVector e (C.vectorEquiv q) = (remarked C e).vectorEquiv q := by
  subst K
  rfl

def transportCoordinates (e : H = K) (D : ℕ+ ↪ Coordinate H) : ℕ+ ↪ Coordinate K := e ▸ D

theorem transport_sum (e : H = K) (D : ℕ+ ↪ Coordinate H) (I : Finset ℕ+) :
    transportVector e (∑ n ∈ I, Finsupp.single (D n) 1) =
      ∑ n ∈ I, Finsupp.single (transportCoordinates e D n) 1 := by
  subst K
  rfl

theorem transport_old (e : H = K) (D : ℕ+ ↪ Coordinate H) (Old : Subgroup (FundamentalGroup W w))
    (old : ∀ n α, label H α = (D n).val → α ∈ Old) :
    ∀ n α, label K α = (transportCoordinates e D n).val → α ∈ Old := by
  subst K
  exact old

theorem constant_hom {u g : C(S,W)} (A : Track u g) (s : S)
    (a : Path w (u s)) (b : Path w (g s))
    (ca : ∀ t, a t = w) (cb : ∀ t, b t = w) (fixed : ∀ r, (A.map (s,r)).1 = w) :
    surfaceHom u s a = surfaceHom g s b := by
  let c := A.spaceHomotopy.evalAt s
  have e : a.trans c = b := by
    apply Path.ext
    funext t
    rw [Path.trans_apply,cb]
    split
    · exact ca _
    · exact fixed _
  apply MonoidHom.ext
  intro x
  apply End.ext
  let d := FundamentalGroupoid.fromPath ⟦a⟧
  let r := FundamentalGroupoid.fromPath ⟦c⟧
  have h : (FundamentalGroup.map u s x).asHom ≫ r = r ≫ (FundamentalGroup.map g s x).asHom :=
    conjugate_eval s A.spaceHomotopy x
  have eb : FundamentalGroupoid.fromPath ⟦b⟧ = d ≫ r := by
    rw [← e]
    exact Path.Homotopic.Quotient.mk_trans _ _
  change d ≫ (FundamentalGroup.map u s x).asHom ≫ inv d =
    FundamentalGroupoid.fromPath ⟦b⟧ ≫ (FundamentalGroup.map g s x).asHom ≫
      inv (FundamentalGroupoid.fromPath ⟦b⟧)
  rw [eb,Category.assoc,← Category.assoc r,← h,IsIso.inv_comp]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]

theorem preferred_constant [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (u : C(S,W)) (s : S) (a : Path w (u s)) (ca : ∀ t, a t = w)
    (C : SubgroupCover w (surfaceImage u s a)) :
    C.preferred u s a s = C.point := by
  refine (C.preferred_spec u s a).1.trans ?_
  apply C.covering.monodromy_eq_apply_one (Γ:=ContinuousMap.const I C.point)
    (γ:=C.access u s a) (e:=⟨C.point,rfl⟩)
  · funext t
    exact C.over.trans (ca t).symm
  · rfl

end

variable {f : C(S,X)} (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+) [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (i : C(X,W)) [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (v : S) (away : ∀ n, v ∉ (B n).active)

include away in
theorem base_fixed (r : I) : draw B L R (v,r) = f v := by
  apply stationary
  intro h
  obtain ⟨n,_,hv⟩ := mem_iUnion₂.mp h
  exact away n hv

def constant_access (away : ∀ n, v ∉ (B n).active) :
    Path (i (f v)) (i (member B L disj sm ef v)) :=
  (Path.refl (i (f v))).cast rfl (congrArg i (base_fixed B L L v away 0))

theorem hom_member :
    surfaceHom (i.comp f) v (Path.refl (i (f v))) =
      surfaceHom (i.comp (member B L disj sm ef)) v
        (constant_access B disj L sm ef i v away) := by
  let g := i.comp (member B L disj sm ef)
  let A := (track B ∅ L disj sm ef).intoAmbient i
  have aux (u : C(S,W)) (A : Track u g) (e : u = i.comp f)
      (fixed : ∀ r, (A.map (v,r)).1 = i (f v)) :
      surfaceHom (i.comp f) v (Path.refl (i (f v))) =
        surfaceHom g v (constant_access B disj L sm ef i v away) := by
    subst u
    exact constant_hom A v _ _ (fun _ => rfl) (fun _ => rfl) fixed
  exact aux _ A (by rw [member_empty]) (fun r => congrArg i (base_fixed B ∅ L v away r))

theorem image_member :
    surfaceImage (i.comp f) v (Path.refl (i (f v))) =
      surfaceImage (i.comp (member B L disj sm ef)) v
        (constant_access B disj L sm ef i v away) :=
  congrArg MonoidHom.range (hom_member B disj L sm ef i v away)

variable (C : SubgroupCover (i (f v)) (surfaceImage (i.comp f) v (Path.refl (i (f v)))))

include away in
theorem preferred_member_point :
    preferred B disj sm ef i v (Path.refl (i (f v))) C L v = C.point := by
  let A := (track B ∅ L disj sm ef).intoAmbient i
  let F := C.preferred (i.comp f) v (Path.refl (i (f v)))
  have hf : (C.projection : C.Total → W) ∘ F = i.comp (member B ∅ disj sm ef) := by
    rw [member_empty]; exact (C.preferred_spec _ _ _).2.1
  let P := A.liftFrom C.projection C.covering F hf
  have eq (r : I) : C.projection (P (v,r)) = i (f v) :=
    (A.liftFrom_projects _ C.covering F hf _).trans (congrArg i (base_fixed B ∅ L v away r))
  exact (C.covering.const_of_comp (P.continuous.comp (continuous_const.prodMk continuous_id))
    (fun a b => (eq a).trans (eq b).symm) 1 0).trans
      ((A.liftFrom_start _ C.covering F hf v).trans
        (preferred_constant (i.comp f) v (Path.refl (i (f v))) (fun _ => rfl) C))

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [T2Space W] [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]

theorem preferred_member :
    preferred B disj sm ef i v (Path.refl (i (f v))) C L =
    (remarked C (image_member B disj L sm ef i v away)).preferred
      (i.comp (member B L disj sm ef)) v (constant_access B disj L sm ef i v away) := by
  let U := i.comp (member B L disj sm ef)
  let b := constant_access B disj L sm ef i v away
  let D := remarked C (image_member B disj L sm ef i v away)
  apply ContinuousMap.ext
  apply congrFun
  apply C.covering.eq_of_comp_eq
    (preferred B disj sm ef i v (Path.refl (i (f v))) C L).continuous (D.preferred U v b).continuous
    _ v
  · exact (preferred_member_point B disj L sm ef i v away C).trans
      (preferred_constant U v b (fun _ => rfl) D).symm
  · exact (preferred_projects B disj sm ef i v _ C L).trans (D.preferred_spec U v b).2.1.symm


theorem vector_continuous [LocallyPathConnectedSpace W] (hi : IsEmbedding i) :
    let a := Path.refl (i (f v))
    let b := constant_access B disj L sm ef i v away
    let h := image_member B disj L sm ef i v away
    let D := remarked C h
    transportVector h (vector B disj L R sm ef i hi.injective v a C) =
      D.vectorEquiv (continuousQLiftInAmbient i hi (track B L R disj sm ef)
        D.projection D.point D.covering (D.preferred (i.comp (member B L disj sm ef)) v b)
        (D.preferred_spec (i.comp (member B L disj sm ef)) v b).2.1
        (member_injective B disj L sm ef) (member_injective B disj R sm ef)
        (member_embedding B disj L sm ef).contMDiff (member_embedding B disj R sm ef).contMDiff) := by
  let a := Path.refl (i (f v))
  let b := constant_access B disj L sm ef i v away
  let h := image_member B disj L sm ef i v away
  let D := remarked C h
  let u := i.comp (member B L disj sm ef)
  let T := track B L R disj sm ef
  dsimp only [vector]
  rw [transportVector_eq]
  apply congrArg D.vectorEquiv
  have changeLift (F G : C(S,C.Total)) (pF : (C.projection : C.Total → W) ∘ F = u)
      (pG : (C.projection : C.Total → W) ∘ G = u) (he : F = G) :
      qLiftInAmbient i hi.injective T C.projection C.point C.covering F pF
        (member_injective B disj L sm ef) (member_injective B disj R sm ef)
        (generic B disj L R sm ef) =
      continuousQLiftInAmbient i hi T C.projection C.point C.covering G pG
        (member_injective B disj L sm ef) (member_injective B disj R sm ef)
        (member_embedding B disj L sm ef).contMDiff (member_embedding B disj R sm ef).contMDiff := by
    subst G
    exact (continuousQLiftInAmbient_eq i hi T C.projection C.point C.covering F pF
      _ _ _ _ T (RelEnds.refl T) (generic B disj L R sm ef)).symm
  exact changeLift _ _ (preferred_projects B disj sm ef i v a C L)
    (D.preferred_spec u v b).2.1 (preferred_member B disj L sm ef i v away C)

/-- In the reindexed cover the chosen terminal marking is literally the
compatible lift of member R. The track is marked with these endpoints. -/
theorem family_marked :
    let b := constant_access B disj L sm ef i v away
    let D := remarked C (image_member B disj L sm ef i v away)
    ∃ m : EndMark (i.comp (member B L disj sm ef)) (i.comp (member B R disj sm ef)) v b D,
      m.IsMarked ((track B L R disj sm ef).intoAmbient i) ∧
      m.terminal = preferred B disj sm ef i v (Path.refl (i (f v))) C R := by
  let b := constant_access B disj L sm ef i v away
  let D := remarked C (image_member B disj L sm ef i v away)
  let u := i.comp (member B L disj sm ef)
  let T := (track B L R disj sm ef).intoAmbient i
  let F := D.preferred u v b
  have hf := (D.preferred_spec u v b).2.1
  refine ⟨⟨T.terminalLift _ D.covering F hf,T.terminalLift_projects _ D.covering F hf,
    T.homotopic_terminalLift _ D.covering F hf⟩,rfl,?_⟩
  have changeLift (P Q : C(S,C.Total)) (hP : (C.projection : C.Total → W) ∘ P = u)
      (hQ : (C.projection : C.Total → W) ∘ Q = u) (eq : P = Q) :
      T.terminalLift _ C.covering P hP = T.terminalLift _ C.covering Q hQ := by subst Q; rfl
  exact (changeLift _ _ hf (preferred_projects B disj sm ef i v _ C L)
    (preferred_member B disj L sm ef i v away C).symm).trans
      (terminal B disj L R sm ef i C.projection C.covering
        (C.preferred (i.comp f) v (Path.refl (i (f v)))) (C.preferred_spec _ _ _).2.1)

section Interior

variable {HW : Type*} [TopologicalSpace HW] (J : ModelWithCorners ℝ (Euc 4) HW)
    [ChartedSpace HW W] [IsManifold J ∞ W] [SecondCountableTopology W] [ConnectedSpace W]

/-- The family formula and the precise Section 6/7 obstruction agree
at every initial member, with the actual constant base path at v. -/
theorem ambient_vector {f : C(S,space J W)} (B : ℕ+ → Patch f)
    (disj : Pairwise fun n m => Disjoint (range (B n).P) (range (B m).P))
    (L R : Finset ℕ+) (sm : letI := euclidean J W; ∀ n, (B n).Smooth)
    (ef : InteriorEmbedding J f) (v : S) (away : ∀ n, v ∉ (B n).active)
    (C : SubgroupCover (f v).val (surfaceImage ((inclusion J W).comp f) v (Path.refl (f v).val))) :
    letI := euclidean J W
    letI := manifold J W
    letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
    letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
    let i := inclusion J W
    let a := Path.refl (f v).val
    let b := constant_access B disj L sm ef i v away
    let h := image_member B disj L sm ef i v away
    transportVector h (vector B disj L R sm ef i (openEmbedding J W).injective v a C) =
      ambientMarkedValue J (v:=v) (b:=b) (remarked C h)
        (member_embedding B disj L sm ef) (member_embedding B disj R sm ef)
        (track B L R disj sm ef) := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  exact vector_continuous B disj L R sm ef (inclusion J W) v away C
    (openEmbedding J W).isEmbedding

/-- Transfer the computed family sum to the exact coordinates used
in the persistence and arbitrary image-track lower bound theorems. -/
theorem ambient_sum {f : C(S,space J W)} (B : ℕ+ → Patch f)
    (disj : Pairwise fun n m => Disjoint (range (B n).P) (range (B m).P))
    (L R : Finset ℕ+) (sm : letI := euclidean J W; ∀ n, (B n).Smooth)
    (ef : InteriorEmbedding J f) (v : S) (away : ∀ n, v ∉ (B n).active)
    (C : SubgroupCover (f v).val (surfaceImage ((inclusion J W).comp f) v (Path.refl (f v).val)))
    (D : ℕ+ ↪ Coordinate (surfaceImage ((inclusion J W).comp f) v (Path.refl (f v).val))) :
    letI := euclidean J W
    letI := manifold J W
    letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
    letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
    let i := inclusion J W
    let a := Path.refl (f v).val
    let b := constant_access B disj L sm ef i v away
    let h := image_member B disj L sm ef i v away
    vector B disj L R sm ef i (openEmbedding J W).injective v a C =
      ∑ n ∈ L ∆ R, Finsupp.single (D n) 1 →
    ambientMarkedValue J (v:=v) (b:=b) (remarked C h)
      (member_embedding B disj L sm ef) (member_embedding B disj R sm ef)
      (track B L R disj sm ef) =
      ∑ n ∈ L ∆ R, Finsupp.single (transportCoordinates h D n) 1 := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  let h := image_member B disj L sm ef (inclusion J W) v away
  dsimp only
  intro hv
  exact (ambient_vector J B disj L R sm ef v away C).symm.trans
    ((congrArg (transportVector h) hv).trans (transport_sum h D (L ∆ R)))

end Interior
end SurfaceConcordance.Band.Family




