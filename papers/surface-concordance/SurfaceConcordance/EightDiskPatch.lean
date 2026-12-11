import SurfaceConcordance.EightDiskCoordinates

/-! The patch is constructed directly from the sheet chart, the two
bounded fiber coordinates and the quotient map. Its entire image lies
in one compact set missing a specified point of the original surface. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle.Double
open Band Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E B X : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    {π : C(E,B)} (D : Double π) (i : C(X,D.Total)) (hi : Function.Injective i)
    (l : E × ℂ → X) (lifted : ∀ a : E × Disk, ‖a.2.val‖ < 1 → i (l (placeDisk a)) = D.q a)
    (j : C(Cylinder,E)) (inj : Function.Injective j)
    (equiv : ∀ z,j (twist z) = D.deck (j z))

include hi lifted in
theorem equal_inside (x y : E × ℂ) (hx : ‖x.2‖ < 1) (hy : ‖y.2‖ < 1) :
    l x = l y ↔ y = x ∨ y = D.ambientTurn x := by
  let a : E × Disk := (x.1,⟨x.2,by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.le⟩)
  let b : E × Disk := (y.1,⟨y.2,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le⟩)
  change l (placeDisk a) = l (placeDisk b) ↔ _
  rw [← hi.eq_iff,lifted a hx,lifted b hy]
  exact D.fibers_placed a b

include inj in
theorem body_injective : Function.Injective (body j) := by
  rintro ⟨x,s,t,v⟩ ⟨y,a,b,w⟩ eq
  have e : (x,s) = (y,a) := inj (congrArg Prod.fst eq)
  have h := (slot_inj t v b w).mp (congrArg Prod.snd eq)
  exact Prod.ext (Prod.mk.inj e).1 (Prod.ext (Prod.mk.inj e).2 (Prod.ext h.1 h.2))

include equiv in
theorem body_turn (z : Chart) : body j (Band.deck z) = D.ambientTurn (body j z) :=
  Prod.ext (equiv (z.1,z.2.1)) (slot_flip _ _)

variable (u : Scale) (one : u 1 = 1) (hu : ∀ t, u t ∈ Icc (-2:ℝ) 2)

def room (z : Chart) := l (body j (compress u z))

include hi lifted hu inj equiv in
theorem room_pairs (z w : Chart) : room l j u z = room l j u w ↔ w = z ∨ w = Band.deck z := by
  unfold room
  rw [D.equal_inside i hi l lifted _ _ (body_lt j _ (compress_in u hu _))
    (body_lt j _ (compress_in u hu _)),← D.body_turn j equiv,← compress_deck,
    (body_injective j inj).eq_iff,(body_injective j inj).eq_iff,
    (compress_inj u).eq_iff,(compress_inj u).eq_iff]

def seat (x : E) : E × ℂ := (x,slot 1 0)
omit [TopologicalSpace E] in
theorem seat_eq (x : E) : seat x = placeDisk (x,pos level) := by
  refine Prod.ext rfl ?_
  change slot 1 0 = ((1/4:ℝ):ℂ)
  rw [Complex.ext_iff,slot_re,slot_im]
  simp
omit [TopologicalSpace E] in
theorem seat_lt (x : E) : ‖(seat x).2‖ < 1 := slot_lt (by norm_num) (by norm_num)

include hi lifted hu one in
theorem room_hit (z : Chart) : room l j u z ∈ range (l ∘ seat) ↔
    z.2.2.2 = 0 ∧ (z.2.2.1 = -1 ∨ z.2.2.1 = 1) := by
  rcases z with ⟨x,s,t,v⟩
  have iff (y) : (l ∘ seat) y = room l j u (x,s,t,v) ↔
      (j (x,narrow s) = y ∧ u t = 1 ∧ narrow v = 0) ∨
      (j (x,narrow s) = D.deck y ∧ u t = -1 ∧ narrow v = 0) := by
    rw [Function.comp_apply,room,D.equal_inside i hi l lifted _ _ (seat_lt y)
      (body_lt j _ (compress_in u hu _))]
    change ((j (x,narrow s),slot (u t) (narrow v)) = (y,slot 1 0) ∨
      (j (x,narrow s),slot (u t) (narrow v)) = (D.deck y,-conj (slot 1 0))) ↔ _
    rw [← slot_flip]
    simp only [Prod.mk.injEq,slot_inj]
  have minus : u (-1) = -1 := (u.odd _).trans (congrArg Neg.neg one)
  constructor
  · rintro ⟨y,h⟩
    rcases (iff y).mp h with ⟨_,a,b⟩|⟨_,a,b⟩
    · exact ⟨narrow.inj (b.trans narrow.zero.symm),.inr (u.inj (a.trans one.symm))⟩
    · exact ⟨narrow.inj (b.trans narrow.zero.symm),.inl (u.inj (a.trans minus.symm))⟩
  · rintro ⟨rfl,rfl|rfl⟩
    · exact ⟨_,(iff (D.deck (j (x,narrow s)))).mpr (.inr ⟨(D.involution _).symm,minus,narrow.zero⟩)⟩
    · exact ⟨_,(iff (j (x,narrow s))).mpr (.inl ⟨rfl,one,narrow.zero⟩)⟩

include hi lifted inj equiv in
theorem reserve : l (seat (j (0,2))) ∉ (l ∘ body j) '' box := by
  rintro ⟨z,hz,h⟩
  have q := (D.equal_inside i hi l lifted _ _ (seat_lt (j (0,2))) (body_lt j z hz)).mp h.symm
  have h1 : z.2.1 ∈ Icc (-1:ℝ) 1 := hz.2.1
  rcases q with e|e
  · have a : (z.1,z.2.1) = (0,(2:ℝ)) := inj (congrArg Prod.fst e)
    have b : z.2.1 = 2 := congrArg Prod.snd a
    linarith [h1.2]
  · have a : (z.1,z.2.1) = twist (0,2) :=
      inj ((congrArg Prod.fst e).trans (equiv _).symm)
    have b : z.2.1 = -2 := congrArg Prod.snd a
    linarith [h1.1]

variable [ChartedSpace (Euc 2) E] [IsManifold (𝓡 2) ∞ E]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [T2Space E] [T2Space X] [SecondCountableTopology E] [SecondCountableTopology X] [CompactSpace E]
    (loc : ∀ z, ‖z.2‖ < 1 → IsLocalDiffeomorphAt prodModel (𝓡 4) ∞ l z)
    (et : Patch.Etale (n:=2) (j ∘ angular))

include hi lifted loc in
theorem seated_embedding : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (l ∘ seat) := by
  have ss : ContMDiff (𝓡 2) prodModel ∞ (seat (E:=E)) :=
    contMDiff_id.prodMk contMDiff_const
  have h : ContMDiff (𝓡 2) (𝓡 4) ∞ (l ∘ seat) :=
    fun x => (loc _ (seat_lt x)).contMDiffAt.comp x (ss x)
  have proj (x) : i (l (seat x)) = D.lift level x := by
    rw [seat_eq]; exact lifted _ (by simpa [pos,abs_of_pos level_pos] using level_lt)
  refine ⟨?_,(h.continuous.isClosedEmbedding (fun a b eq =>
    (D.lift_closed level level_pos).injective ((proj a).symm.trans
      ((congrArg i eq).trans (proj b))))).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro x
  apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ x
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Eventually.of_forall h)
  rw [mfderiv_comp x ((loc _ (seat_lt x)).mdifferentiableAt (by simp))
    (ss.mdifferentiable (by simp) _)]
  apply (loc _ (seat_lt x)).mfderivToContinuousLinearEquiv (by simp) |>.injective.comp
  change Function.Injective (mfderiv (𝓡 2) prodModel seat x)
  have fst : ContMDiff prodModel (𝓡 2) ∞ (Prod.fst : E × ℂ → E) := contMDiff_fst
  have df := mfderiv_comp x (fst.mdifferentiable (by simp) (seat x)) (ss.mdifferentiable (by simp) x)
  rw [show (Prod.fst : E × ℂ → E) ∘ seat = id from rfl,mfderiv_id] at df
  intro v w e
  have p := congrArg (mfderiv prodModel (𝓡 2) Prod.fst (seat x)) e
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← df] at p
  exact p

include loc et hu in
theorem smooth_room : Patch.Etale (n:=4) (room l j u ∘ wrap) := by
  have local_body (z) := loc (realBody j u z) (body_lt j _ (compress_in u hu _))
  have sm := realBody_smooth j et u
  apply External.immersion_corestriction (E:=FourSpace) (n:=4) (m:=4)
    (by simp [FourSpace,Module.finrank_prod]) (id : X → X) IsSmoothEmbedding.id
  · exact fun z => (local_body z).contMDiffAt.comp z (sm z)
  intro z
  change Function.Injective (mfderiv 𝓘(ℝ,FourSpace) (𝓡 4) (l ∘ realBody j u) z)
  rw [mfderiv_comp z ((local_body z).mdifferentiableAt (by simp)) (sm.mdifferentiable (by simp) _)]
  exact ((local_body z).mfderivToContinuousLinearEquiv (by simp)).injective.comp
    (realBody_rank j et u z)

end SurfaceConcordance.DiskBundle.Double
