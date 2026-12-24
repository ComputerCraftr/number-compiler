theory Double_Reverse_Quadratic_Y3_Prefix
  imports Double_Reverse_Quadratic_Mask_Prefix.Double_Reverse_Quadratic_Mask_Prefix
    Double_Reverse_Quadratic_Y123_Source.Double_Reverse_Quadratic_Y123_Source
    Double_Reverse_Quadratic_Decimal_Prefix.Double_Reverse_Quadratic_Decimal_Prefix
    Double_Reverse_Height_Bits3.Double_Reverse_Height_Bits3
begin

lemma y3_mask_prefix: "int (height_prefix 3 999) = witness3_K"
  by (rule mask_certificate_prefix[OF witness3_scaled witness3_mask])

lemma y3_output_prefix:
  "(44)+(20*real y3_prefix_k-99*of_int witness3_K)/(5*10^999) \<le> quadratic_seed_output 3 1 1"
  "quadratic_seed_output 3 1 1 \<le> (44)+(20*real y3_prefix_k-99*of_int witness3_K+9)/(5*10^999)"
proof -
  have affine: "quadratic_seed_output 3 1 1 = 4*(2^3*sqrt 2)-(0)-198*height_mask 3"
    using quadratic_Y3_affine by simp
  have offset: "4*11-(0) = (44::real)" by (simp add: field_simps)
  note bounds = quadratic_mask_coupled_prefix[where i=3 and k=y3_prefix_k
      and m=witness3_K and I=11 and Q="0" and Y="quadratic_seed_output 3 1 1",
      OF affine y3_integer_prefix y3_mask_prefix]
  show "(44)+(20*real y3_prefix_k-99*of_int witness3_K)/(5*10^999) \<le> quadratic_seed_output 3 1 1"
    "quadratic_seed_output 3 1 1 \<le> (44)+(20*real y3_prefix_k-99*of_int witness3_K+9)/(5*10^999)"
    using bounds by (simp_all only: offset)
qed

ML \<open>
  val checked = @{thms y3_mask_prefix y3_output_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic output prefix";
\<close>
end
