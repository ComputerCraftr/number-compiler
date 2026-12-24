theory Double_Reverse_Quadratic_Y2_Prefix
  imports Double_Reverse_Quadratic_Mask_Prefix.Double_Reverse_Quadratic_Mask_Prefix
    Double_Reverse_Quadratic_Y123_Source.Double_Reverse_Quadratic_Y123_Source
    Double_Reverse_Quadratic_Decimal_Prefix.Double_Reverse_Quadratic_Decimal_Prefix
    Double_Reverse_Height_Bits2.Double_Reverse_Height_Bits2
begin

lemma y2_mask_prefix: "int (height_prefix 2 999) = witness2_K"
  by (rule mask_certificate_prefix[OF witness2_scaled witness2_mask])

lemma y2_output_prefix:
  "(1/5)+(20*real y2_prefix_k-99*of_int witness2_K)/(5*10^999) \<le> quadratic_seed_output 2 0 5"
  "quadratic_seed_output 2 0 5 \<le> (1/5)+(20*real y2_prefix_k-99*of_int witness2_K+9)/(5*10^999)"
proof -
  have affine: "quadratic_seed_output 2 0 5 = 4*(2^2*sqrt 2)-(99/5)-198*height_mask 2"
    using quadratic_Y2_affine by simp
  have offset: "4*5-(99/5) = (1/5::real)" by (simp add: field_simps)
  note bounds = quadratic_mask_coupled_prefix[where i=2 and k=y2_prefix_k
      and m=witness2_K and I=5 and Q="99/5" and Y="quadratic_seed_output 2 0 5",
      OF affine y2_integer_prefix y2_mask_prefix]
  show "(1/5)+(20*real y2_prefix_k-99*of_int witness2_K)/(5*10^999) \<le> quadratic_seed_output 2 0 5"
    "quadratic_seed_output 2 0 5 \<le> (1/5)+(20*real y2_prefix_k-99*of_int witness2_K+9)/(5*10^999)"
    using bounds by (simp_all only: offset)
qed

ML \<open>
  val checked = @{thms y2_mask_prefix y2_output_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic output prefix";
\<close>
end
