theory Double_Reverse_Rail_Guard_Windows
  imports Double_Reverse_Rail_Guard_Prefix
    Double_Reverse_Rail_Guard_Projection.Double_Reverse_Rail_Guard_Projection
begin

lemma rail_151_guard_image:
  assumes chain: "guard_reaches 384 False 151 g f h j bs rs"
    and near: "guard_subset h g" and far: "guard_subset j f"
    and an: "guard_admits nested_origin g" and af: "guard_admits (rev nested_origin) f"
    and projected: "rail_guard_projection 150 6 rail_196_151_source_decoded_rows g h"
    and ix: "i < 6"
  shows "seed37_five_window (rail_151_row (Suc k * 384)) (150+i)
      \<in> set (fst (rail_196_151_source_decoded_rows ! (6+i)))"
proof -
  have pos: "0 < (384::nat)" and par: "even (384::nat)" by simp_all
  have n: "guard_admits (rail_face False nested_origin) g"
    and r: "guard_admits (if False then nested_origin else rev nested_origin) f"
    using an af by simp_all
  note terminal = rail_terminal_guard[OF chain near far anchor_decimal anchor_ne n r pos par, of k]
  have row: "rail_151_row (Suc k * 384) =
      (reflected_physical_word 2 ^^ (Suc k * 384)) nested_origin"
    by (simp only: add.commute[of 3005 "Suc k * 384"] funpow_add comp_apply)
  show ?thesis using rail_guard_return_image[OF terminal projected ix]
    by (simp only: seed37_five_window_def row if_False)
qed

local_setup \<open>
  bind_rail_guard_rows @{binding rail_151_guard_rows} @{binding rail_151_return_image}
    @{thms seed196_rup_rows rail_196_151_source_words_def}
    (@{thm rail_151_guard_image} OF
      [@{thm rail_151_guard_inputs(1)}, @{thm cut151_near_closes},
       @{thm cut151_far_closes}, @{thm rail_151_guard_inputs(2)}, @{thm rail_151_guard_inputs(3)}])
\<close>

theorem rail_151_all_laps:
  assumes ix: "i < 6"
  shows "seed37_five_window (rail_151_row (k * 384)) (150+i)
    \<in> set (snd (rail_196_151_source_decoded_rows ! i))"
proof (rule rail_guard_all_laps[where window="\<lambda>n. seed37_five_window (rail_151_row (n*384)) (150+i)",
    OF rail_151_guard_rows rail_196_151_source_words_included ix])
  show "seed37_five_window (rail_151_row (0*384)) (150+i)
    \<in> set (snd (rail_196_151_source_decoded_rows ! i))"
    using seed196_rup_anchor_window[OF ix] by simp
next
  fix n
  show "seed37_five_window (rail_151_row (Suc n*384)) (150+i)
    \<in> set (fst (rail_196_151_source_decoded_rows ! (6+i)))"
    by (rule rail_151_return_image[OF ix])
qed

ML \<open>
  val checked = @{thms rail_151_guard_rows rail_151_return_image rail_151_all_laps};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical rail window projection";
\<close>

end
