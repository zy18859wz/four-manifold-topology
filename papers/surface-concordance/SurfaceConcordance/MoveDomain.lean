import SurfaceConcordance.MoveScalar

/-! The orientation cover of a compact Möbius band and its neat tubular
neighbourhood inside the **three**-manifold. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}


def angular : Plane → Cylinder := fun p => (p.1,p.2)
def twist (p : Cylinder) : Cylinder := (p.1+half,-p.2)
def strip : Set Cylinder := univ ×ˢ Icc (-1:ℝ) 1

theorem strip_compact : IsCompact strip := isCompact_univ.prod isCompact_Icc
theorem strip_frontier (x : Cylinder) :
    x ∈ frontier strip ↔ x.2 = -1 ∨ x.2 = 1 := by
  simp [strip,frontier_prod_eq,frontier_Icc (by norm_num : (-1:ℝ) ≤ 1)]

theorem angular_surj : Function.Surjective angular := by
  rintro ⟨q,t⟩
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨(x,t),rfl⟩

theorem angular_cont : Continuous angular := by unfold angular; fun_prop

theorem angular_open : IsOpenMap angular :=
  (AddCircle.isLocalHomeomorph_coe (1:ℝ)).isOpenMap.prodMap (Homeomorph.refl ℝ).isOpenMap

theorem angular_local (x : Plane) : ∃ V ∈ 𝓝 x, InjOn angular V := by
  obtain ⟨U,op,h,inj⟩ := (AddCircle.isLocalHomeomorph_coe (1:ℝ)).isLocallyInjective x.1
  exact ⟨U ×ˢ univ,prod_mem_nhds (op.mem_nhds h) univ_mem,
    fun _ a _ b e => Prod.ext (inj a.1 b.1 (congrArg Prod.fst e)) (congrArg (Prod.snd (α:=UnitAddCircle)) e)⟩

theorem angular_trans (x y : Plane) (h : angular x = angular y) (z : Plane) :
    angular (z+(y-x)) = angular z := by
  have h1 : (x.1 : UnitAddCircle) = y.1 := congrArg Prod.fst h
  have h2 : x.2 = y.2 := congrArg (Prod.snd (α:=UnitAddCircle)) h
  simp [angular,AddCircle.coe_add,AddCircle.coe_sub,h1,h2]

theorem twist_inv : Function.Involutive twist := by
  intro x
  simp [twist,add_assoc,half_add_half]

theorem twist_free (x : Cylinder) : twist x ≠ x := fun e =>
  half_ne_zero (add_left_cancel ((congrArg Prod.fst e).trans (add_zero _).symm))

theorem twist_strip (x : Cylinder) (h : x ∈ strip) : twist x ∈ strip :=
  ⟨mem_univ _,by have h' : -1 ≤ x.2 ∧ x.2 ≤ 1 := h.2; change -1 ≤ -x.2 ∧ -x.2 ≤ 1; constructor <;> linarith⟩

def reflection : Plane →ₗ[ℝ] Plane :=
  LinearMap.prodMap (LinearMap.id (R:=ℝ) (M:=ℝ)) ((-1:ℝ) • LinearMap.id)

theorem reflection_sign : LinearMap.det reflection < 0 := by
  simp [reflection,LinearMap.det_prodMap]

theorem reflection_acts (x : Plane) : angular (reflection x+(1/2,0)) = twist (angular x) := by
  simp [reflection,angular,twist,half,AddCircle.coe_add]

theorem plane_dim : Module.finrank ℝ Plane = 2 := by simp [Plane,Module.finrank_prod]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M]

/-- A compact, embedded Möbius band in M. It is given on its ordinary
orientation double cover. Only values on the closed strip are used.
T is the trace of the surface in the middle of the product neighbourhood. -/
structure NeatBand (b : Cylinder → M) (T : Set M) : Prop where
  cont : ContinuousOn b strip
  fib : ∀ x ∈ strip, ∀ y ∈ strip, b x = b y ↔ y = x ∨ y = twist x
  seam : ∀ x ∈ strip, b x ∈ T ↔ x.2 = -1 ∨ x.2 = 1
  immersion : ∀ x, angular x ∈ strip → NeatAt 3 angular strip b T x

def normalParam (N : Cylinder × ℝ → M) (u : Scale) (z : Plane × ℝ) :=
  N ((z.1.1,u z.1.2),z.2)

/-- Data obtained by specializing the normal neighbourhood theorem
and compressing its longitudinal coordinate. -/
structure Normal (b : Cylinder → M) (T O : Set M) where
  N : Cylinder × ℝ → M
  u : Scale
  one : u 1 = 1
  middle : ∀ x t, (x,t) ∈ strip → N ((x,t),0) = b (x,t)
  small : ∀ x t s, N ((x,u t),s) ∈ O
  seam : ∀ x t s, N ((x,u t),s) ∈ T ↔ t = -1 ∨ t = 1
  fib : ∀ x t s y r a, N ((x,u t),s) = N ((y,u r),a) ↔
      (y = x ∧ r = t ∧ a = s) ∨ (y = x+half ∧ r = -t ∧ a = -s)
  germ : ∀ (q : Plane) s, RegularAt 3
    (fun z : Plane × ℝ => N (angular z.1,z.2)) ((q.1,u q.2),s)

variable [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    {b : Cylinder → M} {T O : Set M}

theorem NeatBand.normal (h : NeatBand b T) (o : OrientedAtlas 3 M)
    (ct : IsClosed T) (op : IsOpen O) (sub : MapsTo b strip O) :
    Nonempty (Normal b T O) := by
  obtain ⟨U,N,ou,ku,start,hits,pairs,reg⟩ := External.neat_normal (n:=2)
    o plane_dim angular angular_cont angular_open angular_surj angular_local angular_trans
    twist (by unfold twist; fun_prop) twist_inv twist_free
    reflection _ reflection_sign reflection_acts strip strip_compact twist_strip
    b h.cont h.fib T ct (fun x hx => (h.seam x hx).trans (strip_frontier x).symm)
    h.immersion O op sub
  obtain ⟨A,V,_,ov,subA,subV,inside⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_Icc ou ku
  obtain ⟨u,one,mem⟩ := Scale.axial ov subV
  have ok (x : UnitAddCircle) (t : ℝ) : (x,u t) ∈ U := inside ⟨subA (mem_univ _),mem t⟩
  refine ⟨N,u,one,fun x t k => start (x,t) k,fun x t s => (hits _ (ok x t) s).1,?_,?_,
    fun q s => reg (q.1,u q.2) (ok _ _) s⟩
  · intro x t s
    rw [(hits _ (ok x t) s).2,strip_frontier]
    change u t = -1 ∨ u t = 1 ↔ _
    have neg : u (-1) = -1 := (u.odd _).trans (congrArg Neg.neg one)
    exact or_congr (by rw [← neg,u.inj.eq_iff,neg]) (by rw [← one,u.inj.eq_iff,one])
  · intro x t s y r a
    rw [pairs _ (ok x t) _ (ok y r)]
    simp only [twist,Prod.mk.injEq,← u.odd,u.inj.eq_iff,and_assoc]

end SurfaceConcordance.Band

