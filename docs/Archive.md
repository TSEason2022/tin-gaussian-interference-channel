# Papers and release v1.0

Shuo Tan and Syed A. Jafar · [Project on GitHub](https://github.com/TSEason2022/tin-gaussian-interference-channel) · [BibTeX](../CITATION.bib)

The version label **v1.0** belongs to the GitHub research record. The two Zenodo records have different DOIs. The earlier paper has its own arXiv identifier.

## Primary sources

1. **An Exact Universal Noisy-Interference Region in Reduced Parameters for the Two-User Gaussian Interference Channel.** [arXiv:2612.33640v1](https://arxiv.org/abs/2612.33640v1) · [DOI 10.48550/arXiv.2612.33640](https://doi.org/10.48550/arXiv.2612.33640) · [Versioned PDF](https://arxiv.org/pdf/2612.33640v1) · 20 December 2026. This is the source for the universal quarter disk.
2. **Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel.** [Zenodo 25643817](https://doi.org/10.5281/zenodo.25643817) · 26 December 2026. Use this preprint for the four main theorems, their proofs and the appendices.
3. **Lean 4 Formalization of Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel.** [Zenodo 25643783](https://doi.org/10.5281/zenodo.25643783) · 26 December 2026. The [source directory](../lean/) uses the descriptive module name `TIN.Theorems` for the main statements. It includes regenerated verification reports. The [release ZIP](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0/TIN-Lean.zip) packages this source tree separately from the deposited archive.

## Reading copies and original files

The [earlier PDF](../papers/arxiv-2612.33640v1.pdf) is the unmodified arXiv download. Both the [GitHub copy of the long paper](../papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) and the [Zenodo copy](https://doi.org/10.5281/zenodo.25643817) display the same linked DOI beneath the title. Their acknowledgments link to the formal proofs through different repositories.

Both current copies of the long paper identify Shuo Tan and Syed A. Jafar as curators on page 1. Page 26 includes the revised acknowledgment and a disclaimer after the references. The mathematical content and references are unchanged. The PDF attached to the immutable GitHub release v1.0 predates these edits. The Zenodo DOI remains the same.

| File | SHA-256 |
|---|---|
| arXiv PDF, v1 | `28ca8d05c4930cd642da7a25a0f8226d7d7e63213f40faceb981ec76e154a44f` |
| Zenodo PDF, current | `8fb827de637fbcfa22e23d22030cf0ae46230c9715354b354af2ac74193a3265` |
| GitHub PDF, current | `ebd9a00289e3febcfb91bb5843f725304e1719c38c45220f1ca91771f26d3ad7` |
| Zenodo PDF, curator credit without a title-page DOI | `70203d1c29cbd8e75be464b5fbd32a29f7a8683d420ac21b35f06080caa42da5` |
| GitHub PDF, curator credit with the earlier DOI styling | `e142dbc68ade757b7388c0fcf9dc514d8a20ca6bcf3d2491c7b793370964f0a6` |
| Zenodo PDF, disclaimer before curator credit | `d71ea4d25c208108de0c3918d95ed3c1a91cbffd130ff5468bff3f892089da54` |
| GitHub PDF, disclaimer before curator credit | `8d0a581ff7a40cfb041733f3aa8884be50b264c7876b2d84d34331de1ff8d542` |
| Zenodo PDF, revised acknowledgment only | `be01232f43d786391e30e8b699ea980f15fb371416b68df7a22e3ca40174333b` |
| GitHub PDF, revised acknowledgment only | `5be26ca141fc8bea217c57b86b56774ed1ef4bd0d5e0d36f98d6a3b8c9566d08` |
| Zenodo PDF, initial deposit | `20c900f0e5ea851be7bf94f9a14a8c38624df7f140f7d13b03a10a7fd9ac7a34` |
| GitHub PDF, release v1.0 | `d17275d36e404660ee19faa82710a63cbfd41112c3d04c214ce8b47a72db2d30` |
| Zenodo Lean ZIP | `2f6480a467bae54cfdf38db16e4f65d9154dfca47673e5400d9002acfc5f0c0c` |

## Checking a copy

The [repository manifest](../SHA256SUMS) lists every tracked file except itself. Run the following from the project root using the manifests in the same checkout.

```sh
shasum -a 256 -c SHA256SUMS
(cd lean && shasum -a 256 -c SHA256SUMS)
```

The separately attached `SHA256SUMS` in [release v1.0](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0) covers the two reading PDFs and the project Lean ZIP. Run the first command in a directory containing those three downloads and the release checksum file. GitHub’s automatically generated source archives contain the entire repository, including the reading PDFs, so their bytes differ from the Lean ZIP.

A matching digest verifies file identity. See the [verification record](Verification.md) for proof coverage and the [copyright notice](../LICENSE.md) for reuse terms.
