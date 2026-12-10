import DiskLeafTransport

/-! Retain two distinguished disk factors and map all other factors by
their positive meridional character. Elliptic elements of the corresponding
one-factor splitting have elliptic images. -/
namespace EmbeddedSurfaces.DiskDetector
open Alexander SeedDiskCentralizer FiniteDiskAbsence Amalgam TauCeti MulAction
open scoped commutatorElement
universe u
local notation "Z" => Multiplicative ℤ
variable {I : Type} {K : I → Type u} [∀ i, Group (K i)] (a : ∀ i, Marking (K i))
  (p : ∀ i, Peripheral (a i)) (i j : I) (hij : i ≠ j)

private noncomputable def singleVertex (k : I) : K k →* K i := by
  classical
  exact if h : k=i then h ▸ MonoidHom.id _ else (powers (a i)).comp (a k).character
noncomputable def single : Ambient a →* K i :=
  Monoid.PushoutI.lift (singleVertex a i) (powers (a i)) (by
    intro k; by_cases h : k = i
    · subst k
      have he : singleVertex a i i = MonoidHom.id _ := by classical simp [singleVertex]
      rw [he]; rfl
    · have he : singleVertex a i k = (powers (a i)).comp (a k).character := by classical simp [singleVertex,h]
      rw [he]; exact MonoidHom.ext (fun z => congrArg (powers (a i)) (character_powers (a k) z)))
theorem single_here (x : K i) : single a i (Monoid.PushoutI.of i x) = x := by
  rw [single,Monoid.PushoutI.lift_of]; classical simp [singleVertex]
theorem single_other {k : I} (h : k ≠ i) (x : K k) : single a i (Monoid.PushoutI.of k x) = powers (a i) ((a k).character x) := by
  rw [single,Monoid.PushoutI.lift_of]; classical simp [singleVertex,h]
theorem single_μ : single a i (μ a) = (a i).meridian := by
  rw [μ,single,Monoid.PushoutI.lift_base,powers_apply]; exact zpow_one _

abbrev obs := Disk.Pushout (a i) (a j)
abbrev xl := left (powers (a i)) (powers (a j))
abbrev yr := right (powers (a i)) (powers (a j))
private abbrev point : Tail i := ⟨j,Ne.symm hij⟩
private noncomputable abbrev projTail := single (tail a i) (point i j hij)
noncomputable def fold : Binary a i →* obs a i j :=
  Amalgam.lift _ _ (xl a i j) ((yr a i j).comp (projTail a i j hij)) (by
    apply MonoidHom.ext; intro z
    change xl a i j ((a i).meridian ^ z.toAdd) = yr a i j (projTail a i j hij ((μ (tail a i)) ^ z.toAdd))
    rw [map_zpow (projTail a i j hij),show projTail a i j hij (μ (tail a i)) = (a j).meridian from single_μ ..]
    exact edge_identification (powers (a i)) (powers (a j)) z)
noncomputable def detect : Ambient a →* obs a i j := (fold a i j hij).comp (splitAt a i).toMonoidHom

theorem detect_here (x : K i) : detect a i j hij (Monoid.PushoutI.of i x) = xl a i j x := by
  rw [detect,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,splitAt_here,fold,Amalgam.lift_left]
theorem detect_next (x : K j) : detect a i j hij (Monoid.PushoutI.of j x) = yr a i j x := by
  rw [detect,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,splitAt_other a i (Ne.symm hij),fold,Amalgam.lift_right]
  exact congrArg (yr a i j) (single_here (tail a i) (point i j hij) x)
theorem detect_other {k : I} (hk : k ≠ i) (hk' : k ≠ j) :
    detect a i j hij (horizontal a p (FreeGroup.of k)) = 1 := by
  rw [horizontal_letter,detect,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,splitAt_other a i hk,fold,Amalgam.lift_right]
  change yr a i j (single (tail a i) (point i j hij) (Monoid.PushoutI.of ⟨k,hk⟩ (p k).longitude)) = 1
  rw [single_other (tail a i) (point i j hij) (fun h => hk' (congrArg Subtype.val h))]
  simp only [tail,(p k).nullHomology,map_one]

theorem detect_μ : detect a i j hij (μ a) = xl a i j (a i).meridian := by
  rw [μ,← Monoid.PushoutI.of_apply_eq_base (edge a) i,detect_here]; change xl a i j ((a i).meridian ^ (1:ℤ)) = _; rw [zpow_one]

private theorem powers_inj {H : Type*} [Group H] (b : Marking H) : Function.Injective (powers b) :=
  Function.LeftInverse.injective (character_powers b)
noncomputable abbrev tree {A B : Type u} [Group A] [Group B] (x : Marking A) (y : Marking B) :=
  Segment.tree (powers x) (powers y) (powers_inj x) (powers_inj y)
noncomputable abbrev dart {A B : Type u} [Group A] [Group B] (x : Marking A) (y : Marking B) :=
  Segment.baseDart (powers x) (powers y) (powers_inj x) (powers_inj y)

set_option maxHeartbeats 800000 in
theorem fold_elliptic (g : Binary a i) (hg : (tree (a i) (tailMark a i)).IsElliptic g) :
    (tree (a i) (a j)).IsElliptic (fold a i j hij g) := by
  obtain ⟨v,hv⟩ := hg
  have hm : g ∈ stabilizer (Binary a i) v := hv
  let T := tree (a i) (a j)
  let e := dart (a i) (a j)
  obtain ⟨q,hr | hr⟩ := Segment.vertex_stabilizer (powers (a i)) (powers (tailMark a i)) (powers_inj _) (powers_inj _) v
  · rw [hr] at hm
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := hm
    change q * left (powers (a i)) (powers (tailMark a i)) b * q⁻¹ = g at hb
    rw [← hb]
    rw [map_mul,map_mul,map_inv,GTree.isElliptic_conj_iff,fold,Amalgam.lift_left]
    refine ⟨T.src e,mem_stabilizer_iff.mp ?_⟩
    rw [show stabilizer _ (T.src e) = (xl a i j).range from Segment.source_stabilizer ..]; exact ⟨_,rfl⟩
  · rw [hr] at hm
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := hm
    change q * right (powers (a i)) (powers (tailMark a i)) b * q⁻¹ = g at hb
    rw [← hb]
    rw [map_mul,map_mul,map_inv,GTree.isElliptic_conj_iff,fold,Amalgam.lift_right]
    refine ⟨T.tgt e,mem_stabilizer_iff.mp ?_⟩
    rw [show stabilizer _ (T.tgt e) = (yr a i j).range from Segment.target_stabilizer ..]; exact ⟨_,rfl⟩

theorem observed_hyperbolic :
    (tree (a i) (a j)).IsHyperbolic ⁅xl a i j (p i).longitude,yr a i j (p j).longitude⁆ := by
  let T := tree (a i) (a j)
  let e := dart (a i) (a j)
  let x := xl a i j (p i).longitude
  let y := yr a i j (p j).longitude
  have fx : x • T.src e = T.src e := mem_stabilizer_iff.mp (by rw [show stabilizer _ (T.src e) = (xl a i j).range from Segment.source_stabilizer ..]; exact ⟨_,rfl⟩)
  have fy : y • T.tgt e = T.tgt e := mem_stabilizer_iff.mp (by rw [show stabilizer _ (T.tgt e) = (yr a i j).range from Segment.target_stabilizer ..]; exact ⟨_,rfl⟩)
  have stab : stabilizer (obs a i j) e = ((xl a i j).comp (powers (a i))).range := Segment.baseDart_stabilizer ..
  have mx : x • e ≠ e := by
    intro he
    obtain ⟨z,hz⟩ := stab ▸ mem_stabilizer_iff.mpr he
    have inj : Function.Injective (xl a i j) := Function.LeftInverse.injective (retract_left _ _ _ _ : Function.LeftInverse (Disk.toOld (a i) (a j)) _)
    exact (p i).independent 1 one_ne_zero ⟨z.toAdd,(inj hz).trans (zpow_one _).symm⟩
  have my : y • e ≠ e := by
    intro he
    obtain ⟨z,hz⟩ := stab ▸ mem_stabilizer_iff.mpr he
    change xl a i j (powers (a i) z) = yr a i j (p j).longitude at hz
    rw [edge_identification] at hz
    have inj : Function.Injective (yr a i j) := Function.LeftInverse.injective ((Disk.diagram (a i) (a j)).qj_id : Function.LeftInverse _ (yr a i j))
    exact (p j).independent 1 one_ne_zero ⟨z.toAdd,(inj hz).trans (zpow_one _).symm⟩
  have xif : x⁻¹ • T.src e = T.src e := inv_smul_eq_iff.mpr fx.symm
  have xim : x⁻¹ • e ≠ e := fun h => mx (inv_smul_eq_iff.mp h).symm
  change T.IsHyperbolic (x*y*x⁻¹*y⁻¹)
  simpa only [mul_assoc] using VerticalSeed.product_conjugate_hyperbolic T e y x x⁻¹ fy my fx mx xif xim

theorem meridian_fixed {A B : Type u} [Group A] [Group B] (a : Marking A) (b : Marking B) :
    ∃ v : (tree a b).V, (Disk.marking a b).meridian • v = v := by
  let T := tree a b
  let e := dart a b
  refine ⟨T.src e,mem_stabilizer_iff.mp ?_⟩
  rw [show stabilizer _ (T.src e) = (left (powers a) (powers b)).range from Segment.source_stabilizer ..]
  exact ⟨_,rfl⟩

theorem cyclic_stabs {A B : Type u} [Group A] [Group B] (a : Marking A) (b : Marking B)
    (e : (tree a b).E) : ∃ q : Disk.Pushout a b, stabilizer _ e =
    (Subgroup.zpowers (Disk.marking a b).meridian).map (MulAut.conj q).toMonoidHom := by
  obtain ⟨q,hq⟩ := Segment.dart_stabilizer (powers a) (powers b) (powers_inj a) (powers_inj b) e
  refine ⟨q,hq.trans ?_⟩
  congr 1
  rw [MonoidHom.range_comp]
  change (Subgroup.zpowers a.meridian).map (left (powers a) (powers b)) = _
  rw [MonoidHom.map_zpowers]; rfl

theorem disk_root [Nonempty I] (w : FreeGroup I) (hw : FreeBoundary.RootFree w)
    {g : Ambient a} (cg : Commute g (μ a)) (n : ℤ) (he : g^n = horizontal a p w) : n = 1 ∨ n = -1 := by
  have hz := Subgroup.mem_centralizer_singleton_iff.mpr cg
  rw [centralizer_eq a p] at hz
  obtain ⟨⟨m,z⟩,rfl⟩ := hz
  let c := coordinates a p
  have hb : c (1,w) = horizontal a p w := by
    change Monoid.PushoutI.base (edge a) 1 * _ = _; rw [map_one,one_mul]
  have eq : (m,z)^n = ((1:Z),w) :=
    coordinates_injective a p ((c.map_zpow _ _).trans (he.trans hb.symm))
  exact hw z n (congrArg Prod.snd eq)

theorem detected_clean [IsMulTorsionFree (Ambient a)] (w : FreeGroup I) (root : FreeBoundary.RootFree w)
    (det : (tree (a i) (a j)).IsHyperbolic (detect a i j hij (horizontal a p w))) :
    SeamTransport.Clean (marking a) (horizontal a p w) (horizontal_commutes a p w) := by
  let _ : Nonempty I := ⟨i⟩
  let t := tailMark a i
  let T := tree (a i) t
  let e := splitAt a i
  let b := Disk.marking (a i) t
  let h := e (horizontal a p w)
  have hyp : T.IsHyperbolic h := fun he => det (fold_elliptic a i j hij h he)
  have cm : Commute b.meridian h := (splitAt_meridian a i) ▸ (horizontal_commutes a p w).map e
  have ker := SeamTransport.cyclic_edge_kernel T b hyp cm (meridian_fixed _ _) (cyclic_stabs _ _)
  have tf : IsMulTorsionFree (Binary a i) := Function.Injective.isMulTorsionFree e.symm.toMonoidHom e.symm.injective
  have root' := SeamTransport.root_from_meridian_centralizer T b h ker (TowerTorsion.no_involutions tf) (by
    intro g hg n hn
    have c : Commute (e.symm g) (μ a) := (commute_map_iff e.injective).mp (by rwa [e.apply_symm_apply,splitAt_meridian])
    exact disk_root a p w root c n (e.injective (by rw [map_zpow,e.apply_symm_apply]; exact hn)))
  apply SeamTransport.clean_equiv (marking a) b e (splitAt_meridian a i) _ h rfl _ cm
  have hz : b.character h = 1 := (DFunLike.congr_fun (splitAt_character a i) _).trans (horizontal_zero a p w)
  obtain ⟨_,_,_,ht⟩ := AxisRigidity.axis_criterion T hyp b.character b.positive ker (TowerTorsion.no_involutions tf) (Or.inr ⟨hz,root'⟩)
  intro m n hn g hg
  exact (ht m n hn).1.le hg

/-- A boundary seen as an axial commutator cannot be conjugated into a
third, collapsed meridian-longitude edge. This separates the odd seams
before the first vertical surgery. -/
theorem no_slope_to_collapsed (w v : FreeGroup I)
    (det : (tree (a i) (a j)).IsHyperbolic (detect a i j hij (horizontal a p w)))
    (dead : detect a i j hij (horizontal a p v) = 1)
    (m n : ℤ) (hn : n ≠ 0) (q : Ambient a) :
    MulAut.conj q ((μ a)^m * (horizontal a p w)^n) ∉
      (Rim.oldEdge (marking a) (horizontal a p v) (horizontal_commutes a p v)).range := by
  let T := tree (a i) (a j)
  let f := detect a i j hij
  let b := Disk.marking (a i) (a j)
  have mm : f (μ a) = b.meridian := detect_μ ..
  have cm : Commute b.meridian (f (horizontal a p w)) := mm ▸ (horizontal_commutes a p w).map f
  have hyp := AxisRigidity.mixed_hyperbolic T det (SeamTransport.fixed_axis T det cm (meridian_fixed _ _)) m n hn
  rintro ⟨⟨s,z⟩,hz⟩
  change (μ a)^s.toAdd * (horizontal a p v)^z.toAdd = q*((μ a)^m*(horizontal a p w)^n)*q⁻¹ at hz
  have he := congrArg f hz
  simp only [map_mul,map_zpow,map_inv,mm,show f (horizontal a p v) = 1 from dead,one_zpow,mul_one] at he
  have hp : T.IsHyperbolic (b.meridian^s.toAdd) := he ▸ (GTree.isHyperbolic_conj_iff.mpr hyp)
  obtain ⟨u,hu⟩ := meridian_fixed (a i) (a j)
  exact hp ⟨u,mem_stabilizer_iff.mp ((stabilizer _ u).zpow_mem (mem_stabilizer_iff.mpr hu) s.toAdd)⟩

end EmbeddedSurfaces.DiskDetector
