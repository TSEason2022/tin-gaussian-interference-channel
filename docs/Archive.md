# Project files and release v1.0.2

Shuo Tan and Syed A. Jafar · [Project on GitHub](https://github.com/TSEason2022/tin-gaussian-interference-channel) · [BibTeX](../CITATION.bib)

**v1.0.2** distributes the unmodified 15-page arXiv v2 PDF and updates links and citations. The supplemental PDF, Lean proof sources, certificates and recorded checks are unchanged from v1.0.1. The Lean ZIP has a new checksum because its documentation now links to arXiv v2.

**v1.0.1** corrected the attribution and verification notices in the supplemental PDF and Lean package. The earlier responsibility statements in the immutable v1.0 release remain withdrawn. The original article and the two Zenodo records have distinct identifiers.

## Primary sources

1. **An Exact Universal Noisy-Interference Region in Reduced Parameters for the Two-User Gaussian Interference Channel.** [arXiv:2612.33640v2](https://arxiv.org/abs/2612.33640v2) · [DOI 10.48550/arXiv.2612.33640](https://doi.org/10.48550/arXiv.2612.33640) · [Versioned PDF](https://arxiv.org/pdf/2612.33640v2) · Revised 29 December 2026. This is the source for the universal quarter disk.
2. **Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel.** [Zenodo 25643817](https://doi.org/10.5281/zenodo.25643817) · 26 December 2026. AI-generated supplemental material for independent investigation.
3. **Lean 4 Formalization of Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel.** [Zenodo 25643783](https://doi.org/10.5281/zenodo.25643783) · 26 December 2026. The [source directory](../lean/) uses the descriptive module name `TIN.Theorems` for the main statements. It includes regenerated verification reports. The [release ZIP](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0.2/TIN-Lean.zip) packages this source tree separately from the deposited archive.

## Reading copies and original files

The [arXiv PDF](../papers/arxiv-2612.33640v2.pdf) is the unmodified arXiv download. The [GitHub copy of the supplemental material](../papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) includes the revised disclaimer on page 26. The PDF attached to the immutable GitHub release `v1.0` predates this correction. See the [current disclosure](Verification.md#supplemental-material).

Use [SHA256SUMS](../SHA256SUMS) for the files in this checkout. The following digests identify archived copies.

| File | SHA-256 |
|---|---|
| arXiv PDF, v2 | `d65d46062d0f194ba88dc94fd175d1688c1aff975af5f731f1573f7c37ca00a5` |
| arXiv PDF, v1 (historical) | `28ca8d05c4930cd642da7a25a0f8226d7d7e63213f40faceb981ec76e154a44f` |
| Zenodo PDF, before the GitHub disclaimer revision | `8fb827de637fbcfa22e23d22030cf0ae46230c9715354b354af2ac74193a3265` |
| Supplemental PDF with the revised notice on page 26 | `70a8e73b835a484866cce43776b919ac806b1acbb63d0611914e181144dd1620` |
| GitHub PDF, before the disclaimer revision | `ebd9a00289e3febcfb91bb5843f725304e1719c38c45220f1ca91771f26d3ad7` |
| Zenodo PDF, curator line without a title-page DOI | `70203d1c29cbd8e75be464b5fbd32a29f7a8683d420ac21b35f06080caa42da5` |
| GitHub PDF, curator line with the earlier DOI styling | `e142dbc68ade757b7388c0fcf9dc514d8a20ca6bcf3d2491c7b793370964f0a6` |
| Zenodo PDF, disclaimer before curator line | `d71ea4d25c208108de0c3918d95ed3c1a91cbffd130ff5468bff3f892089da54` |
| GitHub PDF, disclaimer before curator line | `8d0a581ff7a40cfb041733f3aa8884be50b264c7876b2d84d34331de1ff8d542` |
| Zenodo PDF, revised acknowledgment only | `be01232f43d786391e30e8b699ea980f15fb371416b68df7a22e3ca40174333b` |
| GitHub PDF, revised acknowledgment only | `5be26ca141fc8bea217c57b86b56774ed1ef4bd0d5e0d36f98d6a3b8c9566d08` |
| Zenodo PDF, initial deposit | `20c900f0e5ea851be7bf94f9a14a8c38624df7f140f7d13b03a10a7fd9ac7a34` |
| GitHub PDF, release v1.0 | `d17275d36e404660ee19faa82710a63cbfd41112c3d04c214ce8b47a72db2d30` |
| GitHub Lean ZIP, v1.0.2 | `d931719dc3f177bc237ea75b6e7ce07a1ee85d5501e4a88c6029493e3bd5e391` |
| GitHub Lean ZIP, v1.0.1 | `b11f75109fd1bb853a6235a6046803c499da32b576aea9cabd05fcb8826a8125` |
| Zenodo Lean ZIP, corrected documentation | `7f039d4f2067e4bef87e54fb7a71ae2e603a9fb7a2d57e7e3139582d461cb077` |
| Zenodo Lean ZIP, prior documentation | `2f6480a467bae54cfdf38db16e4f65d9154dfca47673e5400d9002acfc5f0c0c` |

## Checking a copy

The [repository manifest](../SHA256SUMS) lists every tracked file except itself. Run the following from the project root using the manifests in the same checkout.

```sh
shasum -a 256 -c SHA256SUMS
(cd lean && shasum -a 256 -c SHA256SUMS)
```

The separately attached `SHA256SUMS` in [release v1.0.2](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0.2) covers the two reading PDFs and the project Lean ZIP. Run the first command in a directory containing those three downloads and the release checksum file. GitHub’s automatically generated source archives contain the entire repository, including the reading PDFs, so their bytes differ from the Lean ZIP.

A matching digest verifies file identity. See the [verification record](Verification.md) for proof coverage and the [copyright notice](../LICENSE.md) for reuse terms.
