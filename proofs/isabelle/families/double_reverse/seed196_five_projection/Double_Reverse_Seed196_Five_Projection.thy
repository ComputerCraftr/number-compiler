theory Double_Reverse_Seed196_Five_Projection
  imports Double_Reverse_Seed196_Image.Double_Reverse_Seed196_Image
    Rail_RUP_196_152_Source.Rail_RUP_196_152_Source
begin

text \<open>Thirteen overlapping five-digit buckets describe a 17-digit
aperture. Their four-digit projections are suitable for the existing physical
four-pass image. Projection loses information: inclusion in the projected
cover is not inclusion in the original five-digit cover.\<close>

definition rail5_project4 :: "nat list set list \<Rightarrow> nat list set list" where
  "rail5_project4 buckets =
    map (\<lambda>B. take 4 ` B) buckets @ [drop 1 ` last buckets]"

definition rail5_cover17 :: "nat list set list \<Rightarrow> nat list set" where
  "rail5_cover17 buckets = {xs. length xs = 17 \<and>
    (\<forall>i<13. take 5 (drop i xs) \<in> buckets ! i)}"

lemma rail5_cover17_project:
  assumes size: "length buckets = 13" and mem: "xs \<in> rail5_cover17 buckets"
  shows "xs \<in> seed196_cover (rail5_project4 buckets)"
proof -
  have len: "length xs = 17" and windows:
    "\<And>i. i < 13 \<Longrightarrow> take 5 (drop i xs) \<in> buckets ! i"
    using mem unfolding rail5_cover17_def by auto
  have bucket: "take 4 (drop i xs) \<in> rail5_project4 buckets ! i" if ix: "i < 14" for i
  proof (cases "i < 13")
    case True
    have member: "take 5 (drop i xs) \<in> buckets ! i" by (rule windows[OF True])
    have projected: "take 4 (take 5 (drop i xs)) \<in> take 4 ` (buckets ! i)"
      by (rule imageI[OF member])
    show ?thesis using projected True size
      by (simp add: rail5_project4_def nth_append nth_map)
  next
    case False
    have i: "i = 13" using ix False by arith
    have nz: "buckets \<noteq> []" using size by auto
    have member: "take 5 (drop 12 xs) \<in> last buckets"
      using windows[of 12] size by (simp add: last_conv_nth[OF nz])
    have slice: "take 4 (drop 13 xs) = drop 1 (take 5 (drop 12 xs))"
      by (simp add: drop_take drop_drop)
    have projected: "drop 1 (take 5 (drop 12 xs)) \<in> drop 1 ` last buckets"
      by (rule imageI[OF member])
    show ?thesis using projected size
      by (simp add: i rail5_project4_def nth_append slice)
  qed
  show ?thesis using len bucket unfolding seed196_cover_def by blast
qed

lemma rail5_project4_inclusion:
  assumes sizes: "length A = 13" "length B = 13"
    and included: "\<And>i. i < 13 \<Longrightarrow> A ! i \<subseteq> B ! i"
    and ix: "i < 14"
  shows "rail5_project4 A ! i \<subseteq> rail5_project4 B ! i"
proof (cases "i < 13")
  case True
  show ?thesis using image_mono[OF included[OF True]] sizes True
    by (simp add: rail5_project4_def nth_append nth_map)
next
  case False
  have i: "i = 13" using ix False by arith
  have nz: "A \<noteq> []" "B \<noteq> []" using sizes by auto
  have left: "last A = A ! 12" using last_conv_nth[OF nz(1)] sizes(1) by simp
  have right: "last B = B ! 12" using last_conv_nth[OF nz(2)] sizes(2) by simp
  have last: "last A \<subseteq> last B"
    unfolding left right by (rule included) simp
  show ?thesis using image_mono[OF last] sizes
    by (simp add: i rail5_project4_def nth_append)
qed

definition rail196_152_return5 :: "nat list set list" where
  "rail196_152_return5 = map (set \<circ> fst) (take 13 (drop 13 rail_196_152_source_decoded_rows))"

definition rail196_152_anchor5 :: "nat list set list" where
  "rail196_152_anchor5 = map (set \<circ> snd) (take 13 rail_196_152_source_decoded_rows)"

lemma rail196_152_anchor5_length: "length rail196_152_anchor5 = 13"
  by (simp add: rail196_152_anchor5_def rail_196_152_source_decoded_rows_def
    rail_decode_rows_def rail_196_152_source_rows_def rail_shared_anchor_rows_def
    rail_196_152_source_anchor_def rail_196_152_source_entry_def
    rail_196_152_source_image_def)

lemma rail196_152_anchor5_entry:
  "[5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5] \<in> rail5_cover17 rail196_152_anchor5"
proof -
  have all: "list_all (\<lambda>i. take 5 (drop i [5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5])
      \<in> rail196_152_anchor5 ! i) [0..<13]"
    unfolding rail196_152_anchor5_def rail_196_152_source_decoded_rows_def
      rail_decode_rows_def rail_196_152_source_rows_def rail_shared_anchor_rows_def
      rail_196_152_source_anchor_def rail_196_152_source_entry_def
      rail_196_152_source_image_def rail_196_152_source_words_def
    by code_simp
  show ?thesis using all by (simp add: rail5_cover17_def list_all_iff)
qed

lemma rail196_152_rup_projected_inclusion:
  assumes ix: "i < 14"
  shows "rail5_project4 rail196_152_return5 ! i \<subseteq>
    rail5_project4 rail196_152_anchor5 ! i"
proof -
  have len: "length rail_196_152_source_decoded_rows = 27"
    by (simp add: rail_196_152_source_decoded_rows_def rail_decode_rows_def
      rail_196_152_source_rows_def rail_shared_anchor_rows_def
      rail_196_152_source_anchor_def rail_196_152_source_entry_def
      rail_196_152_source_image_def)
  have sizes: "length rail196_152_return5 = 13" "length rail196_152_anchor5 = 13"
    using len by (simp_all add: rail196_152_return5_def rail196_152_anchor5_def)
  have subset: "rail196_152_return5 ! j \<subseteq> rail196_152_anchor5 ! j"
    if j: "j < 13" for j
  proof -
    have source: "set (fst (rail_196_152_source_decoded_rows ! (13+j))) \<subseteq>
      set (snd (rail_196_152_source_decoded_rows ! (13+j)))"
      using rail_196_152_source_words_included j len by auto
    have lengths: "length rail_196_152_source_entry = 13"
      "length rail_196_152_source_anchor = 13" "length rail_196_152_source_image = 13"
      by (simp_all add: rail_196_152_source_entry_def rail_196_152_source_anchor_def
        rail_196_152_source_image_def)
    have same: "snd (rail_196_152_source_decoded_rows ! (13+j)) =
        snd (rail_196_152_source_decoded_rows ! j)"
      unfolding rail_196_152_source_decoded_rows_def rail_decode_rows_def
        rail_196_152_source_rows_def rail_shared_anchor_rows_def
      using j lengths by (simp add: nth_append nth_zip)
    show ?thesis using source same j len
      by (simp add: rail196_152_return5_def rail196_152_anchor5_def nth_map nth_take nth_drop)
  qed
  show ?thesis by (rule rail5_project4_inclusion[OF sizes subset ix])
qed

lemma seed196_projected_cover_mono:
  assumes "\<And>i. i < 14 \<Longrightarrow> A ! i \<subseteq> B ! i"
  shows "seed196_cover A \<subseteq> seed196_cover B"
  using assms unfolding seed196_cover_def by blast

lemma seed196_rup_return_projected_cover:
  "seed196_cover (rail5_project4 rail196_152_return5) \<subseteq>
   seed196_cover (rail5_project4 rail196_152_anchor5)"
  by (rule seed196_projected_cover_mono) (rule rail196_152_rup_projected_inclusion)

text \<open>Actual cut-152 physical steps and the source-linked 96-block port
are inherited from the physical binding. The remaining premise is a symbolic
image inclusion for every block, not a finite replay or a consequence of the
stored end-of-cycle RUP inclusion. The projected result deliberately makes no
claim that an original five-digit cover has been maintained.\<close>

theorem seed196_five_projected_physical_invariant:
  fixes covers :: "nat \<Rightarrow> nat list set list"
  assumes size: "length (covers 0) = 13"
    and entry: "[5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5] \<in> rail5_cover17 (covers 0)"
    and image: "\<And>k. seed196_cover (rail4_block (seed196_physical_port k)
        (rail5_project4 (covers k))) \<subseteq>
      seed196_cover (rail5_project4 (covers (Suc k)))"
  shows "take 17 (seed196_152_aperture (seed196_152_row k) 0) \<in>
    seed196_cover (rail5_project4 (covers k))"
    and "aperture_port_admitted (seed196_152_aperture (seed196_152_row k) 0)
      (seed196_physical_port k)"
proof -
  let ?invariant = "\<lambda>k ds. length ds = 18 \<and>
    take 17 ds \<in> seed196_cover (rail5_project4 (covers k))"
  have start: "?invariant 0 (seed196_152_aperture (seed196_152_row 0) 0)"
    using rail5_cover17_project[OF size entry]
    by (simp add: seed196_3016_literal_aperture numeral_eq_Suc)
  have step: "?invariant (Suc k) (fst (aperture_four ds (seed196_physical_port k) exterior))"
    if inv: "?invariant k ds" and ext: "exterior < 2" for k ds exterior
  proof -
    obtain bit where bit: "bit < 2" and project:
      "take 17 (fst (aperture_four ds (seed196_physical_port k) exterior)) =
       fst (aperture_four (take 17 ds) (seed196_physical_port k) bit)"
      using aperture_four_projection[OF inv[THEN conjunct1], of "seed196_physical_port k" exterior] by blast
    have member: "fst (aperture_four (take 17 ds) (seed196_physical_port k) bit) \<in>
        seed196_cover (rail4_block (seed196_physical_port k) (rail5_project4 (covers k)))"
      by (rule rail4_block_sound[OF inv[THEN conjunct2] bit])
    have successor: "fst (aperture_four (take 17 ds) (seed196_physical_port k) bit) \<in>
        seed196_cover (rail5_project4 (covers (Suc k)))"
      using member image[of k] by blast
    have nz: "ds \<noteq> []" using inv by auto
    show ?thesis using successor inv[THEN conjunct1] aperture_four_length[OF nz, of "seed196_physical_port k" exterior]
      by (simp only: project; blast)
  qed
  have actual: "?invariant k (seed196_152_aperture (seed196_152_row k) 0)"
    by (rule seed196_symbolic_reachable[OF start step])
  show "take 17 (seed196_152_aperture (seed196_152_row k) 0) \<in>
      seed196_cover (rail5_project4 (covers k))" using actual by blast
  show "aperture_port_admitted (seed196_152_aperture (seed196_152_row k) 0)
      (seed196_physical_port k)" by (rule seed196_block_port_admitted)
qed

text \<open>The image premise is required for 192 blocks. It does not follow from
the RUP return inclusion. The latter is used only after the last image has
been shown to lie in the independently reconstructed return cover.\<close>

corollary seed196_five_projected_physical_wrap:
  fixes covers :: "nat \<Rightarrow> nat list set list"
  assumes anchor: "covers 0 = rail196_152_anchor5"
    and image: "\<And>p. p < 192 \<Longrightarrow>
      seed196_cover (rail4_block (seed196_physical_port p) (rail5_project4 (covers p))) \<subseteq>
      seed196_cover (rail5_project4 (covers (Suc p)))"
    and final: "seed196_cover (rail5_project4 (covers 192)) \<subseteq>
      seed196_cover (rail5_project4 rail196_152_return5)"
  shows "take 17 (seed196_152_aperture (seed196_152_row k) 0) \<in>
    seed196_cover (rail5_project4 (covers (k mod 192)))"
proof -
  have step: "seed196_cover (rail4_block (seed196_physical_port n)
        (rail5_project4 (covers (n mod 192)))) \<subseteq>
      seed196_cover (rail5_project4 (covers (Suc n mod 192)))" for n
  proof -
    have small: "n mod 192 < 192" by simp
    have action: "seed196_cover (rail4_block (seed196_physical_port n)
          (rail5_project4 (covers (n mod 192)))) \<subseteq>
        seed196_cover (rail5_project4 (covers (Suc (n mod 192))))"
      using image[OF small] by (simp only: seed196_port_mod192)
    have eq: "Suc n mod 192 = Suc (n mod 192) mod 192" by (metis mod_Suc_eq)
    show ?thesis
    proof (cases "Suc (n mod 192) = 192")
      case True
      then show ?thesis using action final seed196_rup_return_projected_cover anchor
        by (subst eq; simp only: True; simp; blast)
    next
      case False
      then have "Suc (n mod 192) < 192" using small by arith
      then show ?thesis using action by (subst eq; simp)
    qed
  qed
  show ?thesis
    by (rule seed196_five_projected_physical_invariant(1)
      [where covers="\<lambda>n. covers (n mod 192)", OF _ _ step])
      (use rail196_152_anchor5_length rail196_152_anchor5_entry anchor in simp_all)
qed

ML \<open>
 val checked = @{thms rail5_project4_def rail5_cover17_def rail5_cover17_project
   rail5_project4_inclusion rail196_152_anchor5_length rail196_152_anchor5_entry
   rail196_152_rup_projected_inclusion
   seed196_projected_cover_mono seed196_rup_return_projected_cover
   seed196_five_projected_physical_invariant seed196_five_projected_physical_wrap};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted five-window physical projection";
\<close>
end
