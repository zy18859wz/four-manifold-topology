import SurfaceConcordance.EightUniformTrace

/-! A single ball attachment transports a relative isotopy between the
actual chosen lifts. The two first coordinates at the ends are unchanged. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {Z E X Y Q : Type} [TopologicalSpace Z] [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]
    {p : C(E,Z)} {R : Set S} {u v : C(S,E)}

def Transported (p : C(E,Z)) (c : C(X,Z)) [ChartedSpace (Euc 4) (Pull p c)]
    (R : Set S) (u v : C(S,E)) (g : Bool → S → X) : Prop :=
  ∃ H : C(S × I,Pull p c), (∀ x,(H (x,0)).val = (u x,g false x)) ∧
    (∀ x,(H (x,1)).val = (v x,g true x)) ∧
    (∀ x ∈ R,∀ t,H (x,t) = H (x,0)) ∧ ContMDiff (cyl 2) (𝓡 4) ∞ H ∧
    ∀ t, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x => H (x,t))

variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ Y]
    {D : Disks 4 Unit X} {T : Disks 4 Unit Q} {ψ : Rim ≃ₜ Rim}

theorem transport_step (cov : IsCoveringMap p)
    (o : InteriorOrientation (𝓡 4) X) (s : Bool → C(S,space (𝓡 4) X))
    (es : ∀ i,InteriorEmbedding (𝓡 4) (s i))
    (b : C(Disk,space (𝓡 4) X)) (pos : PositiveInterior (𝓡 4) o b)
    (ds : Disjoint (range b) (⋃ i,range (s i))) (disk : ∀ x,D.e () x = (b x).val)
    (G : Step Y D T ψ) (j : X → Y) (agrees : ∀ x : D.remains, j x.val = G.base x)
    (smooth : ∀ x ∉ range (D.e ()), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (g : Bool → S → Y)
    (next : ∀ i y,∃ h : (s i y).val ∈ D.remains, G.base ⟨(s i y).val,h⟩ = g i y)
    (c : C(X,Z)) {r : C(Y,X)} (pin : Pinches G r)
    [ChartedSpace (Euc 4) (Pull p c)] [IsManifold (𝓡 4) ∞ (Pull p c)]
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p c))
    [ChartedSpace (Euc 4) (Pull p (c.comp r))] [IsManifold (𝓡 4) ∞ (Pull p (c.comp r))]
    [T2Space (Pull p (c.comp r))] [SecondCountableTopology (Pull p (c.comp r))]
    (dq : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p (c.comp r)))
    (old : Transported p c R u v (fun i x => (s i x).val)) :
    Transported p (c.comp r) R u v g := by
  obtain ⟨A,h₀,h₁,steady,sm,emb⟩ := old
  let π := forget p c
  let f := (π : Pull p c → X) ∘ A
  obtain ⟨Φ,cm,ini,fix,off⟩ := move_trace o s es b pos ds D disk f (dp.contMDiff.comp sm)
  obtain ⟨m,mi,over,stat⟩ := lift_motion (p:=π) (pull_cover p c cov) Φ cm ini
  let J := j ∘ (Φ 1) ∘ π
  have inD (z) : Φ 1 (f z) ∈ D.remains := GraphBuild.Stabilize.outside_remains _ (off z)
  have back (z) : r (J (A z)) = Φ 1 (f z) :=
    (congrArg r (agrees ⟨_,inD z⟩)).trans (pin.1 _)
  have loc (z) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ J (A z) :=
    (dp (A z)).comp (K:=𝓡 4) (P:=Y)
      (((Φ 1).isLocalDiffeomorph _).comp (K:=𝓡 4) (P:=Y) (smooth _ (off z)))
  have cj : Continuous (J ∘ A) := continuous_iff_continuousAt.mpr fun z =>
    (loc z).contMDiffAt.continuousAt.comp A.continuous.continuousAt
  let B : C(S × I,Pull p (c.comp r)) :=
    ⟨fun z => ⟨((m (A z)).val.1,J (A z)),(m (A z)).property.trans
      (congrArg c ((over (A z)).trans (back z).symm))⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp
        (m.continuous.comp A.continuous))).prodMk cj).subtype_mk _⟩
  have inj (t) : Function.Injective (fun x => B (x,t)) := by
    intro x y eq
    apply (emb t).isEmbedding.injective
    apply mi
    have q : J (A (x,t)) = J (A (y,t)) := congrArg (fun e => e.val.2) eq
    exact Subtype.ext (Prod.ext (congrArg (fun e => e.val.1) eq)
      (((over _).trans (back _).symm).trans
        ((congrArg r q).trans ((back _).trans (over _).symm))))
  have ends (i x) (z : S × I) (e : π (A z) = (s i x).val) :
      (B z).val = ((A z).val.1,g i x) := by
    have h : ∀ t, Φ t (π (A z)) = π (A z) := fun t => by rw [e,fix]
    obtain ⟨d,k⟩ := next i x
    exact Prod.ext (congrArg (fun y => y.val.1) (stat _ h))
      ((congrArg j ((h 1).trans e)).trans ((agrees ⟨_,d⟩).trans k))
  refine ⟨B,fun x => (ends false x (x,0) (congrArg Prod.snd (h₀ x))).trans
      (congrArg (fun z : E × X => (z.1,g false x)) (h₀ x)),
    fun x => (ends true x (x,1) (congrArg Prod.snd (h₁ x))).trans
      (congrArg (fun z : E × X => (z.1,g true x)) (h₁ x)),?_,
    trace_smooth _ dq A B J (fun _ => rfl) loc sm emb inj⟩
  intro x hx t
  exact Subtype.ext (congrArg (fun e => ((m e).val.1,J e)) (steady x hx t))

end SurfaceConcordance.Sum.Glue.Six.History
