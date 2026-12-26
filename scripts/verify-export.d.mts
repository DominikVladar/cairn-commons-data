export function sha256Hex(data: string | Uint8Array): string;
export function merkleRoot(leaves: string[]): string;
export function verifyManifest(
  manifest: { format: string; files: { name: string; sha256: string; lines: number }[]; merkleRoot: string },
  root: string,
): string[];
export function findClaim(root: string, ref: string): Record<string, unknown> | null;
