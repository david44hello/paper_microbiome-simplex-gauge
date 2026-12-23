# Cryptographic Timestamp Proof — paper_microbiome-simplex-gauge (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_microbiome-simplex-gauge (v3)`
- **Proof Package Generated:** `2026-12-23 15:12:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `851074ac7dbf860eebebbb6d47cc43b8d97da9e680991c707c8b3e5c9b99815a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:12:22 UTC** (signed by DigiCert, serial `0xA6DE0D69DC28488F57A59A81744AC5D2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `microbiome_simplex_gauge_v3.pdf` | 869,253 | `0c9691c5be3bdc0c6161d0ee41125b3fcb70cee5f4142339cb5a1265fe6975a7` |
| `microbiome_simplex_gauge_v3_source.zip` | 189,024 | `c732c4ca3d3eb85d018682266f079e2dc9d4a91e3634025253d3803acdffc98b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `851074ac7dbf860eebebbb6d47cc43b8d97da9e680991c707c8b3e5c9b99815a`) at **`2026-12-23 15:12:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `microbiome_simplex_gauge_v3.pdf.tsr` certifies `microbiome_simplex_gauge_v3.pdf` (SHA-256 `0c9691c5be3bdc0c6161d0ee41125b3fcb70cee5f4142339cb5a1265fe6975a7`) at **`2026-12-23 15:12:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `851074ac7dbf860eebebbb6d47cc43b8d97da9e680991c707c8b3e5c9b99815a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `microbiome_simplex_gauge_v3.pdf.ots` certifies `microbiome_simplex_gauge_v3.pdf` (SHA-256 `0c9691c5be3bdc0c6161d0ee41125b3fcb70cee5f4142339cb5a1265fe6975a7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `microbiome_simplex_gauge_v3.pdf` and `microbiome_simplex_gauge_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
