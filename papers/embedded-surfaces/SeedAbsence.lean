import DiskDetector
import SeamWords

/-! Marked-label exclusion at the actual parity seeds, after checking
the vertical boundary-slope transporters in each preliminary group. -/
namespace EmbeddedSurfaces.ParitySeed
open Alexander Amalgam RecognizedTower ProductRecognition SurgerySpan VerticalSeed
open DoubleEmbedding FreeBoundary SeedDiskCentralizer SeamTransport
open scoped commutatorElement
universe u v
local notation "Z" => Multiplicative ℤ

private theorem not_comm {J : Type*} {x y : J} (h : y ≠ x) :
    ¬Commute (FreeGroup.of x) (FreeGroup.of y) := by
  classical
  exact fun hc => h (FreeGroup.mem_zpowers_of_iff.mp (FreeGroup.commute_of_iff.mp hc) (y,true) (by simp))

private theorem condition {A K : MarkedGroup.{u}} {U : Type v} [Group U] (f : Horizontal U A)
    (C : Subgroup U) (γ : Z ≃* C) (kn : KnotDatum K)
    (clean : Clean A.mark (h f C γ) (f.central _)) {x y : U} (non : ¬Commute x y) :
    Conditions (K := K.carrier) A.mark (h f C γ) (f.central _) :=
  conditions_of_knot_facts A.mark _ _ (edge_injective f C γ) clean (f.derived _)
    ⟨_,_,(f.central x).symm,(f.central y).symm,fun he => non ((commute_map_iff f.faithful).mp he)⟩
    kn.centralizers kn.nonsolvable

private theorem change_clean {G : Type*} [Group G] {a : Marking G} {x y : G} (he : x = y)
    (cx : Commute a.meridian x) (cy : Commute a.meridian y) (h : Clean a x cx) : Clean a y cy := by
  subst y; exact h

private theorem exclude {A K F : MarkedGroup.{u}} (h : A.carrier) (c : Commute A.mark.meridian h)
    (hyp : Conditions (K := K.carrier) A.mark h c) (kn : KnotDatum F)
    (absent : Absent A F) (different : PreliminarySpectrum.Different K F) :
    Absent (PreliminarySpectrum.rim A K h c) F := by
  intro C u hr
  obtain ⟨q,_,h'⟩ := inherit_distinct hyp (nonmetabelian_of_not_solvable kn.nonsolvable) different hr
  exact absent _ _ h'

/-- A chronological realization of all records with rigidity of every
compatible meridian-fixing terminal automorphism on the input curves. -/
def Recovered {P : Type*} [Group P] {I : Type*} (A : State.{u} P)
    (labels : I → MarkedGroup.{u}) (l : List (Entry I P)) : Prop :=
  ∃ z : State.{u} P, Nonempty (History A labels z (l.map Entry.record)) ∧
    ∀ (φ : P ≃* P) (g : z.carrier ≃* z.carrier), g z.mark.meridian = z.mark.meridian →
      (∀ p, g (z.pushOff p) = z.pushOff (φ p)) → ∀ e ∈ l,
      ∃ q : P, φ e.cut.curve = MulAut.conj q e.cut.curve ∨ φ e.cut.curve = MulAut.conj q e.cut.curve⁻¹

section Even
variable (r : ℕ) {D : EvenIndex r → Type u} [∀ i, Group (D i)] (marks : ∀ i, Marking (D i))
  (per : ∀ i, Peripheral (marks i)) (zero : ∀ i, (per i).longitude ∈ commutator (D i))
  {k : MarkedGroup.{u}} (kn : KnotDatum k)
private abbrev ei : EvenIndex r := (0,true)
private abbrev ej : EvenIndex r := (0,false)
private theorem even_detect :
  let q := DiskDetector.detect marks (ei r) (ej r) (by intro h; exact Bool.noConfusion (congrArg Prod.snd h))
  (DiskDetector.tree (marks (ei r)) (marks (ej r))).IsHyperbolic (q (horizontal marks per (EvenSeam.seam (r+1)))) := by
  let i := ei r
  let j := ej r
  have hn : i ≠ j := by intro h; exact Bool.noConfusion (congrArg Prod.snd h)
  let q := DiskDetector.detect marks i j hn
  let φ := q.comp (horizontal marks per)
  have h := SeamWords.evenImage r φ (DiskDetector.xl marks i j (per i).longitude) (DiskDetector.yr marks i j (per j).longitude)
    (by change q (horizontal marks per (FreeGroup.of i)) = _; rw [horizontal_letter]; exact DiskDetector.detect_here ..)
    (by change q (horizontal marks per (FreeGroup.of j)) = _; rw [horizontal_letter]; exact DiskDetector.detect_next ..)
    (fun _ hs ht => DiskDetector.detect_other marks per i j hn hs ht)
  change (DiskDetector.tree (marks i) (marks j)).IsHyperbolic (φ _)
  rw [h]; exact DiskDetector.observed_hyperbolic marks per i j

theorem even_absent [∀ i, IsMulTorsionFree (D i)] (F : MarkedGroup.{u}) (fk : KnotDatum F)
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (distinct : PreliminarySpectrum.Different k F) :
    Absent (state (evenSurface r marks per zero kn)).toMarkedGroup F := by
  let f := diskHorizontal marks per zero
  let : IsMulTorsionFree (Ambient marks) := FiniteDiskTorsion.ambient marks
  have hi : ei r ≠ ej r := by intro h; exact Bool.noConfusion (congrArg Prod.snd h)
  have clean := DiskDetector.detected_clean marks per (ei r) (ej r) hi _ (EvenSeam.seam_root r) (even_detect r marks per)
  have ht : VerticalSeed.w (evenC r) (evenCoord r) = EvenSeam.seam (r+1) := EvenSeam.coordinate_one .. 
  have ch : Clean (marking marks) (h f (evenC r) (evenCoord r)) (f.central _) := by
    change Clean _ (horizontal marks per (VerticalSeed.w _ _)) _
    simpa only [ht] using clean
  apply exclude _ _ (condition f _ _ kn ch (not_comm (Ne.symm hi))) fk _ distinct
  exact FiniteDiskAbsence.absent_of_abelian_centralizers marks F (nonmetabelian_of_not_solvable fk.nonsolvable) cent
/-- The full even seed-to-terminal group theorem, with only disk and
vertical knot inputs, signed consecutive cut records, and label distinctions. -/
theorem even_recover [∀ i, IsMulTorsionFree (D i)]
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    {I : Type v} (labels : I → MarkedGroup.{u}) (knots : ∀ i, KnotDatum (labels i))
    (l : List (Entry I (DoubleEmbedding.Double (evenC r))))
    (first : ∀ e ∈ l.head?, e.cut.curve = evenWord r) (chain : l.IsChain (fun e f => Follows e.cut f.cut))
    (distinct : (l.map Entry.label).Nodup) (pairwise : DistinctLabels labels)
    (other : ∀ i, PreliminarySpectrum.Different k (labels i)) :
    Recovered (state (evenSurface r marks per zero kn)) labels l :=
  (even_initial r marks per zero kn).recover labels knots l first chain distinct pairwise
    (fun i => even_absent r marks per zero kn _ (knots i) cent (other i))

end Even

section Odd
variable (r : ℕ) {D : Letter (r+1) → Type u} [∀ i, Group (D i)] (marks : ∀ i, Marking (D i))
  (per : ∀ i, Peripheral (marks i)) (zero : ∀ i, (per i).longitude ∈ commutator (D i))
  {k k₂ : MarkedGroup.{u}} (kn : KnotDatum k) (kn₂ : KnotDatum k₂)
private abbrev oi : Letter (r+1) := .a 0
private abbrev oj : Letter (r+1) := .b 0
private theorem diff : oi r ≠ oj r := by intro h; cases h
private theorem odd_detect :
  let q := DiskDetector.detect marks (oi r) (oj r) (diff r)
  (DiskDetector.tree (marks (oi r)) (marks (oj r))).IsHyperbolic (q (horizontal marks per (secondBoundary (r+1)))) := by
  let i := oi r
  let j := oj r
  let q := DiskDetector.detect marks i j (diff r)
  let φ := q.comp (horizontal marks per)
  have h := SeamWords.oddImage r φ (DiskDetector.xl marks i j (per i).longitude) (DiskDetector.yr marks i j (per j).longitude)
    (by change q (horizontal marks per (FreeGroup.of i)) = _; rw [horizontal_letter]; exact DiskDetector.detect_here ..)
    (by change q (horizontal marks per (FreeGroup.of j)) = _; rw [horizontal_letter]; exact DiskDetector.detect_next ..)
    (fun _ hs ht => DiskDetector.detect_other marks per i j (diff r) hs ht)
  change (DiskDetector.tree (marks i) (marks j)).IsHyperbolic (φ _)
  rw [h,TauCeti.GTree.isHyperbolic_inv_iff]
  exact DiskDetector.observed_hyperbolic marks per i j

private theorem finiteLetters : Finite (Letter (r+1)) := by
  let f : Fin (r+1) ⊕ (Fin (r+1) ⊕ Unit) → Letter (r+1)
    | .inl i => .a i
    | .inr (.inl i) => .b i
    | .inr (.inr _) => .c
  apply Finite.of_surjective f
  rintro (_|_|_)
  · exact ⟨.inl _,rfl⟩
  · exact ⟨.inr (.inl _),rfl⟩
  · exact ⟨.inr (.inr ()),rfl⟩

private theorem odd_absent_pair [∀ i, IsMulTorsionFree (D i)] (F : MarkedGroup.{u}) (fk : KnotDatum F)
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (distinct : PreliminarySpectrum.Different k F) (distinct₂ : PreliminarySpectrum.Different k₂ F)
    (C W : Subgroup (SurfaceFree (r+1))) (γ : Z ≃* C) (η : Z ≃* W)
    (firstClean : Clean (marking marks) (horizontal marks per (w C γ)) (horizontal_commutes ..))
    (secondClean : Clean (marking marks) (horizontal marks per (w W η)) (horizontal_commutes ..))
    (no : ∀ m n : ℤ, n ≠ 0 → ∀ q : Ambient marks,
      MulAut.conj q (SeedDiskCentralizer.μ marks ^ m * horizontal marks per (w W η) ^ n) ∉
      (l (diskHorizontal marks per zero) C γ).range) :
    Absent (state (odd (diskHorizontal marks per zero) C γ kn W η kn₂)).toMarkedGroup F := by
  let := finiteLetters r
  let : IsMulTorsionFree (Ambient marks) := FiniteDiskTorsion.ambient marks
  let A := FiniteDiskAbsence.socket marks
  let f := diskHorizontal marks per zero
  let B := PreliminarySpectrum.rim A k (h f C γ) (f.central _)
  let f' := afterFirst f C γ kn
  let V := W.map (incl C)
  let γ' := secondCoordinate C W η
  have cf := condition f C γ kn firstClean (not_comm (Ne.symm (diff r)))
  have absent₁ := exclude (h f C γ) (f.central _) cf fk (FiniteDiskAbsence.absent_of_abelian_centralizers marks F
    (nonmetabelian_of_not_solvable fk.nonsolvable) cent) distinct
  let i := oi r
  let j := oj r
  have qm : B.mark.meridian = L (k := k) f C γ A.mark.meridian := ConcreteRimStep.meridian_identification _ _ _ _ _
  have eqw : h f' V γ' = L (k := k) f C γ (f.ι (w W η)) := by
    change extension f C γ kn (incl C (VerticalSeed.w W η)) = _
    rw [extension_base]
  have cm : Commute B.mark.meridian (L f C γ (f.ι (w W η))) := eqw ▸ f'.central (VerticalSeed.w V γ')
  have clB := clean_old_vertex (l f C γ) (VerticalSeed.j (k := k)) (edge_injective f C γ)
    (Rim.proj_split k.mark).injective (Rim.toOld _ _ _ _) (fun _ => retract_left ..) A.mark B.mark qm
    (f.ι (w W η)) (f.central _) cm secondClean no
  have clean : Clean B.mark (h f' V γ') (f'.central _) := change_clean eqw.symm cm _ clB
  have hi : Function.Injective (incl C) := by
    apply Monoid.PushoutI.of_injective (i := false)
    intro s; cases s
    · exact Subtype.val_injective
    · exact fun _ _ h => congrArg Prod.fst h
  have nf : ¬Commute (incl C (FreeGroup.of i)) (incl C (FreeGroup.of j)) :=
    fun hh => not_comm (Ne.symm (diff r)) ((commute_map_iff hi).mp hh)
  exact exclude _ _ (condition f' V γ' kn₂ clean nf) fk absent₁ distinct₂

theorem odd_absent [∀ i, IsMulTorsionFree (D i)] (F : MarkedGroup.{u}) (fk : KnotDatum F)
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (mal : Malnormal (Rim.oldEdge (marks .c) (per .c).longitude (per .c).commutes).range)
    (distinct : PreliminarySpectrum.Different k F) (distinct₂ : PreliminarySpectrum.Different k₂ F) :
    Absent (state (oddSurface r kn kn₂ marks per zero)).toMarkedGroup F := by
  let := finiteLetters r
  let : IsMulTorsionFree (Ambient marks) := FiniteDiskTorsion.ambient marks
  let i := oi r
  let j := oj r
  have hyp := odd_detect r marks per
  have complex := DiskDetector.detected_clean marks per i j (diff r) _ (boundary_roots (r+1)).2 hyp
  have leaf := leaf_clean marks per (.c : Letter (r+1)) mal
  have dead := DiskDetector.detect_other marks per i j (diff r) (k := .c)
    (by change Letter.c ≠ Letter.a _; intro hh; cases hh) (by change Letter.c ≠ Letter.b _; intro hh; cases hh)
  have forward := DiskDetector.no_slope_to_collapsed marks per i j (diff r) _ (firstBoundary (r+1)) hyp dead
  have ec : w (oddC r) (oddCoord r) = firstBoundary (r+1) := EvenSeam.coordinate_one ..
  have ew : w (oddW r) (oddCoord₂ r) = secondBoundary (r+1) := EvenSeam.coordinate_one ..
  apply odd_absent_pair r marks per zero kn kn₂ F fk cent distinct distinct₂ (oddC r) (oddW r) (oddCoord r) (oddCoord₂ r)
  · simpa only [ec,firstBoundary] using leaf
  · simpa only [ew] using complex
  · simpa only [l,h,ec,ew,diskHorizontal] using forward

/-- Distinct peripheral lattices share the meridional direction. Once a mixed
slope in the second lattice has no conjugate in the first, the converse holds
provided the first is clean and the two coordinates in it are independent. -/
private theorem no_reverse {A : Type*} [Group A] (a : Marking A) (x y : A)
    (cx : Commute a.meridian x) (cy : Commute a.meridian y)
    (ci : Function.Injective (Rim.oldEdge a x cx)) (clean : Clean a x cx)
    (forward : ∀ m n : ℤ, n ≠ 0 → ∀ q : A,
        MulAut.conj q (a.meridian^m * y^n) ∉ (Rim.oldEdge a x cx).range)
    (m n : ℤ) (hn : n ≠ 0) (q : A) :
    MulAut.conj q (a.meridian^m * x^n) ∉ (Rim.oldEdge a y cy).range := by
  rintro ⟨⟨s,t⟩, eqn⟩
  let p : Z × Z := (Multiplicative.ofAdd m, Multiplicative.ofAdd n)
  let u := Rim.oldEdge a x cx
  change a.meridian^s.toAdd * y^t.toAdd = q * u p * q⁻¹ at eqn
  by_cases ht : t.toAdd = 0
  · rw [ht,zpow_zero,mul_one] at eqn
    have central : u (s,1) = a.meridian^s.toAdd := by change _ * x^(0:ℤ) = _; rw [zpow_zero,mul_one]; rfl
    have hq : q⁻¹ ∈ u.range := clean m n hn q⁻¹ ⟨(s,1),by rw [inv_inv]; exact central.trans eqn⟩
    obtain ⟨w,hw⟩ := (u.range.inv_mem hq : (q⁻¹)⁻¹ ∈ u.range)
    rw [inv_inv] at hw
    have com : Commute q (u p) := hw ▸ (Commute.all w p).map u
    have hp : (s,1) = p := ci (central.trans (eqn.trans (by rw [com.eq,mul_inv_cancel_right])))
    exact hn (congrArg (fun z : Z × Z => z.2.toAdd) hp).symm
  · apply forward s.toAdd t.toAdd ht q⁻¹
    exact ⟨p,by rw [MulAut.conj_apply,eqn]; simp [mul_assoc]; rfl⟩

theorem odd_absent_v2 [∀ i, IsMulTorsionFree (D i)] (F : MarkedGroup.{u}) (fk : KnotDatum F)
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (mal : Malnormal (Rim.oldEdge (marks .c) (per .c).longitude (per .c).commutes).range)
    (distinct : PreliminarySpectrum.Different k F) (distinct₂ : PreliminarySpectrum.Different k₂ F) :
    Absent (state (oddSurfaceV2 r kn kn₂ marks per zero)).toMarkedGroup F := by
  let := finiteLetters r
  let : IsMulTorsionFree (Ambient marks) := FiniteDiskTorsion.ambient marks
  let i := oi r
  let j := oj r
  have hyp := odd_detect r marks per
  have complex := DiskDetector.detected_clean marks per i j (diff r) _ (boundary_roots (r+1)).2 hyp
  have leaf := leaf_clean marks per (.c : Letter (r+1)) mal
  have dead := DiskDetector.detect_other marks per i j (diff r) (k := .c)
    (by change Letter.c ≠ Letter.a _; intro hh; cases hh) (by change Letter.c ≠ Letter.b _; intro hh; cases hh)
  have forward := DiskDetector.no_slope_to_collapsed marks per i j (diff r) _ (firstBoundary (r+1)) hyp dead
  have ec : w (oddC r) (oddCoord r) = firstBoundary (r+1) := EvenSeam.coordinate_one ..
  have ew : w (oddW r) (oddCoord₂ r) = secondBoundary (r+1) := EvenSeam.coordinate_one ..
  have ci : Function.Injective (Rim.oldEdge (marking marks) (horizontal marks per (firstBoundary (r+1))) (horizontal_commutes ..)) := by
    simpa only [l,h,ec,diskHorizontal] using edge_injective (diskHorizontal marks per zero) (oddC r) (oddCoord r)
  have reverse := no_reverse (marking marks) (horizontal marks per (firstBoundary (r+1)))
    (horizontal marks per (secondBoundary (r+1))) (horizontal_commutes ..) (horizontal_commutes ..) ci leaf forward
  apply odd_absent_pair r marks per zero kn kn₂ F fk cent distinct distinct₂ (oddW r) (oddC r) (oddCoord₂ r) (oddCoord r)
  · simpa only [ew] using complex
  · simpa only [ec,firstBoundary] using leaf
  · simpa only [l,h,ec,ew,diskHorizontal,marking] using reverse

/-- The full odd seed-to-terminal group theorem. The first boundary
is a single old longitude, whose disk-knot peripheral subgroup is malnormal. -/
theorem odd_recover [∀ i, IsMulTorsionFree (D i)]
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (mal : Malnormal (Rim.oldEdge (marks .c) (per .c).longitude (per .c).commutes).range)
    {I : Type v} (labels : I → MarkedGroup.{u}) (knots : ∀ i, KnotDatum (labels i))
    (l : List (Entry I (OddDouble.Surface (oddC r) (oddW r))))
    (first : ∀ e ∈ l.head?, e.cut.curve = HNNExtension.t) (chain : l.IsChain (fun e f => Follows e.cut f.cut))
    (distinct : (l.map Entry.label).Nodup) (pairwise : DistinctLabels labels)
    (other : ∀ i, PreliminarySpectrum.Different k (labels i)) (other₂ : ∀ i, PreliminarySpectrum.Different k₂ (labels i)) :
    Recovered (state (oddSurface r kn kn₂ marks per zero)) labels l :=
  (odd_initial r kn kn₂ marks per zero).recover labels knots l first chain distinct pairwise
    (fun i => odd_absent r marks per zero kn kn₂ _ (knots i) cent mal (other i) (other₂ i))

/-- Source-order odd seed, with B₁ attached along the inverse boundary
word and B₂ along c, exactly as in the displayed presentations of §5. -/
theorem odd_recover_v2 [∀ i, IsMulTorsionFree (D i)]
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (mal : Malnormal (Rim.oldEdge (marks .c) (per .c).longitude (per .c).commutes).range)
    {I : Type v} (labels : I → MarkedGroup.{u}) (knots : ∀ i, KnotDatum (labels i))
    (l : List (Entry I (OddDouble.Surface (oddW r) (oddC r))))
    (first : ∀ e ∈ l.head?, e.cut.curve = HNNExtension.t) (chain : l.IsChain (fun e f => Follows e.cut f.cut))
    (distinct : (l.map Entry.label).Nodup) (pairwise : DistinctLabels labels)
    (other : ∀ i, PreliminarySpectrum.Different k (labels i)) (other₂ : ∀ i, PreliminarySpectrum.Different k₂ (labels i)) :
    Recovered (state (oddSurfaceV2 r kn kn₂ marks per zero)) labels l :=
  (odd_initial_v2 r kn kn₂ marks per zero).recover labels knots l first chain distinct pairwise
    (fun i => odd_absent_v2 r marks per zero kn kn₂ _ (knots i) cent mal (other i) (other₂ i))

end Odd
end EmbeddedSurfaces.ParitySeed
